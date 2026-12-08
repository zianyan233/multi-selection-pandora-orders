import Mathlib

/-!
# End-to-End Formalization: Multi-Selection Pandora Search with Nonobligatory Inspection

This file formalizes the finite-support multi-selection Pandora's box model with nonobligatory
inspection, unrestricted and restricted policy classes (`V_h`, `O_1`, `O_2`, `Menu r`, `Phases r`,
`Committing`, `FixedReserve r`, `FixedSample`, and privately randomized mixtures), and proves:
1. Bellman optimality and policy-class characterizations (`evalPolicy_le_bellmanV`, `bellmanV_attained`,
   `evalO1_le_bellmanO1`, `evalO2_le_bellmanO2`, `evalPolicy_IsFixedSample_le`);
2. Sharp closed-claim budget and predesignated reserve constants (`r/h` general lower bound and
   tightness `budget_ratio_ge`, `budget_ratio_tight`, `fixed_reserve_ge`, `fixed_reserve_tight`);
3. Exact `0` infimum for fixed nonadaptive inspection sets (`fixed_sample_inf_zero`);
4. Universal `1/2` and `1 - 2 * Real.exp (-2)` lower bounds (`O1_ge_half_Vh`, `committing_le_O1`,
   `committing_ge_one_sub_two_exp_neg_two`, `orders_ge_one_sub_two_exp_neg_two`);
5. Tight parametric upper-bound families (`one_order_upper_family` showing `O_1 / V_2 → 30/31` and
   `committing_upper_family` showing `Committing / V_2 → 8/9`).

Finite-instance exact DP computations for the 4-box minimax separation and the `m ∈ {1, 3, 4, 6}`
unbounded-family instances are verified in `scripts/verify.py`.
-/

namespace MultiPandora
open Finset

noncomputable section

/-! ## 1. Finite-Support Model, Top-k Selection, and Policy Trees -/

/-- A finite-support independent box with nonnegative prizes, nonnegative cost, and total mass 1. -/
structure Box where
  cost : ℝ
  support : List (ℝ × ℝ)
  cost_nonneg : 0 ≤ cost
  prob_nonneg : ∀ pv ∈ support, 0 ≤ pv.1
  prize_nonneg : ∀ pv ∈ support, 0 ≤ pv.2
  prob_sum : (support.map Prod.fst).sum = 1

namespace Box

/-- Prior expected prize `μ_i = E[v_i]`. -/
def mean (b : Box) : ℝ :=
  (b.support.map fun pv => pv.1 * pv.2).sum

theorem mean_nonneg (b : Box) : 0 ≤ b.mean := by
  unfold mean
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨pv, hpv, rfl⟩
  exact mul_nonneg (b.prob_nonneg pv hpv) (b.prize_nonneg pv hpv)

/-- Expected excess above `σ`: `E[(v - σ)^+]`. -/
def surplus (b : Box) (σ : ℝ) : ℝ :=
  (b.support.map fun pv => pv.1 * max (pv.2 - σ) 0).sum

/-- A reservation value `σ` solving `E[(v - σ)^+] = cost`. -/
def HasResVal (b : Box) (σ : ℝ) : Prop :=
  b.surplus σ = b.cost

/-- Clipped capped prize `Z_i(v) = max 0 (min v σ)`. -/
def clippedCap (σ v : ℝ) : ℝ := max 0 (min v σ)

/-- Expected clipped capped prize `E[max 0 (min v σ)]`. -/
def meanClippedCap (b : Box) (σ : ℝ) : ℝ :=
  (b.support.map fun pv => pv.1 * clippedCap σ pv.2).sum

end Box

/-- A multi-selection Pandora instance with `n` boxes, selection limit `k`, and closed budget `h ≤ k`. -/
structure Instance (n : ℕ) where
  boxes : Fin n → Box
  k : ℕ
  h : ℕ
  hk : 1 ≤ k
  hh : h ≤ k

/-- Sum of up to `k` entries from a list `l` (selecting an optimal subset of indices of size `≤ k`). -/
def topKSum (k : ℕ) (l : List ℝ) : ℝ :=
  (Finset.univ.filter (fun T : Finset (Fin l.length) => T.card ≤ k)).sup'
    ⟨∅, by simp⟩ (fun T => ∑ i ∈ T, l[i])

theorem topKSum_ge_subset (k : ℕ) (l : List ℝ) {T : Finset (Fin l.length)} (hT : T.card ≤ k) :
    ∑ i ∈ T, l[i] ≤ topKSum k l :=
  Finset.le_sup' (fun S : Finset (Fin l.length) => ∑ i ∈ S, l[i]) (by simp [hT])

theorem topKSum_attained (k : ℕ) (l : List ℝ) :
    ∃ T : Finset (Fin l.length), T.card ≤ k ∧ topKSum k l = ∑ i ∈ T, l[i] := by
  obtain ⟨T, hT, heq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter (fun T : Finset (Fin l.length) => T.card ≤ k))
    ⟨∅, by simp⟩ (fun T => ∑ i ∈ T, l[i])
  exact ⟨T, (Finset.mem_filter.mp hT).2, heq⟩

theorem topKSum_nonneg (k : ℕ) (l : List ℝ) : 0 ≤ topKSum k l := by
  have h0 : (∅ : Finset (Fin l.length)).card ≤ k := by simp
  simpa using topKSum_ge_subset k l h0

/-- Adaptive deterministic policy tree over remaining unopened boxes `U`. -/
inductive Policy (n k h : ℕ) : Finset (Fin n) → Type
  | stop {U : Finset (Fin n)} (S_open S_closed : Finset (Fin n))
      (h_open : S_open ⊆ Finset.univ \ U)
      (h_closed : S_closed ⊆ U)
      (h_ch : S_closed.card ≤ h)
      (h_tot : S_open.card + S_closed.card ≤ k) : Policy n k h U
  | inspect {U : Finset (Fin n)} (i : Fin n) (hi : i ∈ U)
      (cont : ℝ → Policy n k h (U.erase i)) : Policy n k h U

/-- Expected net utility of a policy tree `π` from remaining set `U` and observed history `obs`. -/
def evalPolicy {n : ℕ} (inst : Instance n) :
    ∀ {U : Finset (Fin n)}, Policy n inst.k inst.h U → (Fin n → ℝ) → ℝ
  | _, .stop S_open S_closed _ _ _ _, obs =>
      ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean
  | _, .inspect i _ cont, obs =>
      ((inst.boxes i).support.map fun pv =>
        pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2)).sum - (inst.boxes i).cost

theorem list_sum_map_le {α : Type*} (l : List α) {f g : α → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Stopping reward at state `(U, obs)` when up to `h` closed boxes from `U` may be claimed. -/
def stopVal {n : ℕ} (inst : Instance n) (U : Finset (Fin n)) (obs : Fin n → ℝ) : ℝ :=
  (Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) =>
    p.1 ⊆ Finset.univ \ U ∧ p.2 ⊆ U ∧ p.2.card ≤ inst.h ∧ p.1.card + p.2.card ≤ inst.k)).sup'
    (by
      refine ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp)
    (fun p => ∑ i ∈ p.1, obs i + ∑ j ∈ p.2, (inst.boxes j).mean)

theorem stopVal_ge {n : ℕ} (inst : Instance n) {U : Finset (Fin n)} (obs : Fin n → ℝ)
    {S_open S_closed : Finset (Fin n)}
    (ho : S_open ⊆ Finset.univ \ U) (hc : S_closed ⊆ U)
    (hh : S_closed.card ≤ inst.h) (ht : S_open.card + S_closed.card ≤ inst.k) :
    ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean ≤ stopVal inst U obs := by
  unfold stopVal
  exact Finset.le_sup' (fun p : Finset (Fin n) × Finset (Fin n) =>
    ∑ i ∈ p.1, obs i + ∑ j ∈ p.2, (inst.boxes j).mean)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (S_open, S_closed), ho, hc, hh, ht⟩)

theorem stopVal_attained {n : ℕ} (inst : Instance n) (U : Finset (Fin n)) (obs : Fin n → ℝ) :
    ∃ S_open S_closed : Finset (Fin n),
      S_open ⊆ Finset.univ \ U ∧ S_closed ⊆ U ∧
      S_closed.card ≤ inst.h ∧ S_open.card + S_closed.card ≤ inst.k ∧
      stopVal inst U obs = ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean := by
  unfold stopVal
  obtain ⟨⟨S_open, S_closed⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) =>
      p.1 ⊆ Finset.univ \ U ∧ p.2 ⊆ U ∧ p.2.card ≤ inst.h ∧ p.1.card + p.2.card ≤ inst.k))
    (by
      refine ⟨((∅, ∅) : Finset (Fin n) × Finset (Fin n)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp)
    (fun p => ∑ i ∈ p.1, obs i + ∑ j ∈ p.2, (inst.boxes j).mean)
  rcases Finset.mem_filter.mp hmem with ⟨_, ho, hc, hh, ht⟩
  exact ⟨S_open, S_closed, ho, hc, hh, ht, heq⟩

/-- Bellman optimal value `V_h(U, obs)`. -/
def bellmanV {n : ℕ} (inst : Instance n) (U : Finset (Fin n)) (obs : Fin n → ℝ) : ℝ :=
  if hU : U = ∅ then stopVal inst ∅ obs
  else
    max (stopVal inst U obs)
      (U.attach.sup' (Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
        fun ⟨i, _⟩ =>
          ((inst.boxes i).support.map fun pv =>
            pv.1 * bellmanV inst (U.erase i) (Function.update obs i pv.2)).sum -
            (inst.boxes i).cost)
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (by assumption)

theorem evalPolicy_le_bellmanV {n : ℕ} (inst : Instance n) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ),
      evalPolicy inst π obs ≤ bellmanV inst U obs
  | U, .stop S_open S_closed ho hc hh ht, obs => by
      have hs := stopVal_ge inst obs ho hc hh ht
      unfold bellmanV
      split_ifs with hU
      · subst hU; exact hs
      · exact le_max_of_le_left hs
  | U, .inspect i hi cont, obs => by
      have hU : U ≠ ∅ := Finset.ne_empty_of_mem hi
      have hind : ∀ pv ∈ (inst.boxes i).support,
          pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤
            pv.1 * bellmanV inst (U.erase i) (Function.update obs i pv.2) := by
        intro pv hpv
        exact mul_le_mul_of_nonneg_left
          (evalPolicy_le_bellmanV inst (cont pv.2) (Function.update obs i pv.2))
          ((inst.boxes i).prob_nonneg pv hpv)
      have hsum : ((inst.boxes i).support.map fun pv =>
            pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2)).sum -
            (inst.boxes i).cost ≤
          ((inst.boxes i).support.map fun pv =>
            pv.1 * bellmanV inst (U.erase i) (Function.update obs i pv.2)).sum -
            (inst.boxes i).cost := by
        linarith [list_sum_map_le (inst.boxes i).support hind]
      have hsup := Finset.le_sup' (fun j : {x // x ∈ U} =>
        ((inst.boxes j.1).support.map fun pv =>
          pv.1 * bellmanV inst (U.erase j.1) (Function.update obs j.1 pv.2)).sum -
          (inst.boxes j.1).cost) (Finset.mem_attach U ⟨i, hi⟩)
      unfold bellmanV
      rw [dite_eq_right_of_eq_false (eq_false hU)]
      exact le_max_of_le_right (hsum.trans hsup)
termination_by U _ _ => U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi

/-- Unrestricted root optimum `V_h` starting with no observations. -/
def optV {n : ℕ} (inst : Instance n) : ℝ :=
  bellmanV inst Finset.univ (fun _ => 0)

theorem bellmanV_attained {n : ℕ} (inst : Instance n) :
    ∀ (U : Finset (Fin n)) (obs : Fin n → ℝ),
      ∃ π : Policy n inst.k inst.h U, evalPolicy inst π obs = bellmanV inst U obs := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    intro obs
    by_cases hU : U = ∅
    · subst hU
      obtain ⟨So, Sc, ho, hc, hh, ht, heq⟩ := stopVal_attained inst ∅ obs
      refine ⟨.stop So Sc ho hc hh ht, ?_⟩
      simp [evalPolicy, bellmanV, heq]
    · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      let Q : {x // x ∈ U} → ℝ := fun j =>
        ((inst.boxes j.1).support.map fun pv =>
          pv.1 * bellmanV inst (U.erase j.1) (Function.update obs j.1 pv.2)).sum -
          (inst.boxes j.1).cost
      obtain ⟨⟨i₀, hi₀⟩, _, hi₀_eq⟩ :=
        Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr hne) Q
      have hb_eq : bellmanV inst U obs = max (stopVal inst U obs) (Q ⟨i₀, hi₀⟩) := by
        unfold bellmanV
        rw [dite_eq_right_of_eq_false (eq_false hU), hi₀_eq]
      by_cases hstop : Q ⟨i₀, hi₀⟩ ≤ stopVal inst U obs
      · obtain ⟨So, Sc, ho, hc, hh, ht, heq⟩ := stopVal_attained inst U obs
        refine ⟨.stop So Sc ho hc hh ht, ?_⟩
        rw [evalPolicy, ← heq, hb_eq, max_eq_left hstop]
      · have hlt : (U.erase i₀).card < m := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hi₀
        have hcont : ∀ v : ℝ, ∃ πv : Policy n inst.k inst.h (U.erase i₀),
            evalPolicy inst πv (Function.update obs i₀ v) =
              bellmanV inst (U.erase i₀) (Function.update obs i₀ v) :=
          fun v => ih (U.erase i₀).card hlt (U.erase i₀) rfl (Function.update obs i₀ v)
        choose cont hcont_eq using hcont
        refine ⟨.inspect i₀ hi₀ cont, ?_⟩
        rw [evalPolicy, hb_eq, max_eq_right (le_of_not_ge hstop)]
        simp only [Q, hcont_eq]

/-! ## 2. Restricted Policy Classes -/

/-- First element of permutation/list `ord` that currently lies in `U`. -/
def firstLive {n : ℕ} (ord : List (Fin n)) (U : Finset (Fin n)) : Option (Fin n) :=
  ord.find? (fun i => decide (i ∈ U))

theorem firstLive_mem {n : ℕ} {ord : List (Fin n)} {U : Finset (Fin n)} {i : Fin n}
    (h : firstLive ord U = some i) : i ∈ U := by
  unfold firstLive at h
  exact of_decide_eq_true (List.find?_some (p := fun x => decide (x ∈ U)) h)

/-- `IsSingleOrder ord π` (`O_1`): every inspection opens `firstLive ord U`. -/
def IsSingleOrder {n k h : ℕ} (ord : List (Fin n)) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | _, .stop _ _ _ _ _ _ => True
  | U, .inspect i _ cont =>
      firstLive ord U = some i ∧ ∀ v, IsSingleOrder ord (cont v)

/-- `IsTwoOrder ord₁ ord₂ π` (`O_2`): starts on `ord₁` and may switch permanently to `ord₂`. -/
def IsTwoOrder {n k h : ℕ} (ord₁ ord₂ : List (Fin n)) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | U, π =>
      IsSingleOrder ord₂ π ∨
      match π with
      | .stop _ _ _ _ _ _ => True
      | .inspect i _ cont =>
          firstLive ord₁ U = some i ∧ ∀ v, IsTwoOrder ord₁ ord₂ (cont v)

/-- `IsMenuOrders ords π` (`Menu r`): at every node, inspects `firstLive (ords j) U` for some `j`. -/
def IsMenuOrders {n k h r : ℕ} (ords : Fin r → List (Fin n)) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | _, .stop _ _ _ _ _ _ => True
  | U, .inspect i _ cont =>
      (∃ j : Fin r, firstLive (ords j) U = some i) ∧ ∀ v, IsMenuOrders ords (cont v)

/-- `IsForwardPhases ords π`: advances monotonically along a list of permutations. -/
def IsForwardPhases {n k h : ℕ} :
    List (List (Fin n)) → ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | [], _, .stop _ _ _ _ _ _ => True
  | [], _, .inspect _ _ _ => False
  | _ :: _, _, .stop _ _ _ _ _ _ => True
  | ord :: rest, U, π@(.inspect i _ cont) =>
      IsForwardPhases rest π ∨
      (firstLive ord U = some i ∧ ∀ v, IsForwardPhases (ord :: rest) (cont v))
termination_by ords U _ => (ords.length, U.card)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (by assumption))

/-- `IsCommitting I π` (BHL26 Def 3.32): only inspects in `I` and only claims closed in `univ \ I`. -/
def IsCommitting {n k h : ℕ} (I : Finset (Fin n)) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | _, .stop _ S_closed _ _ _ _ => S_closed ⊆ Finset.univ \ I
  | _, .inspect i _ cont => i ∈ I ∧ ∀ v, IsCommitting I (cont v)

/-- `IsFixedReserve R ord π`: permanently reserves `R` (`|R| ≤ r`), opens `univ \ R` in order `ord`. -/
def IsFixedReserve {n k h : ℕ} (R : Finset (Fin n)) (ord : List (Fin n))
    {_U : Finset (Fin n)} (π : Policy n k h _U) : Prop :=
  IsCommitting (Finset.univ \ R) π ∧ IsSingleOrder ord π

/-- `IsFixedSample M π`: inspects all of `M` regardless of observations, then stops. -/
def IsFixedSample {n k h : ℕ} (M : Finset (Fin n)) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Prop
  | U, .stop _ _ _ _ _ _ => Disjoint M U ∧ (Finset.univ \ U) ∩ M = M
  | _U, .inspect i _ cont => i ∈ M ∧ ∀ v, IsFixedSample M (cont v)

/-! ## 3. Restricted Bellman Equations and Randomized Mixtures -/

/-- A privately randomized policy as a finite convex combination of deterministic policies. -/
structure RandPolicy (n k h : ℕ) (P : Policy n k h Finset.univ → Prop) where
  support : List (ℝ × Policy n k h Finset.univ)
  prob_nonneg : ∀ pπ ∈ support, 0 ≤ pπ.1
  prob_sum : (support.map Prod.fst).sum = 1
  valid : ∀ pπ ∈ support, P pπ.2

/-- Expected utility of a randomized policy. -/
def evalRandPolicy {n : ℕ} (inst : Instance n) {P : Policy n inst.k inst.h Finset.univ → Prop}
    (μ : RandPolicy n inst.k inst.h P) : ℝ :=
  (μ.support.map fun pπ => pπ.1 * evalPolicy inst pπ.2 (fun _ => 0)).sum

theorem evalRandPolicy_le_bound {n : ℕ} (inst : Instance n)
    {P : Policy n inst.k inst.h Finset.univ → Prop}
    (μ : RandPolicy n inst.k inst.h P) {B : ℝ}
    (hB : ∀ π, P π → evalPolicy inst π (fun _ => 0) ≤ B) :
    evalRandPolicy inst μ ≤ B := by
  unfold evalRandPolicy
  have h1 : ∀ pπ ∈ μ.support, pπ.1 * evalPolicy inst pπ.2 (fun _ => 0) ≤ pπ.1 * B := by
    intro pπ hpπ
    exact mul_le_mul_of_nonneg_left (hB pπ.2 (μ.valid pπ hpπ)) (μ.prob_nonneg pπ hpπ)
  have h2 := list_sum_map_le μ.support h1
  have h3 : (μ.support.map fun pπ => pπ.1 * B).sum =
      (μ.support.map Prod.fst).sum * B := by
    induction μ.support with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h3, μ.prob_sum, one_mul] at h2
  exact h2

/-- One-order Bellman value `F_ord(U, obs)`. -/
def bellmanO1 {n : ℕ} (inst : Instance n) (ord : List (Fin n))
    (U : Finset (Fin n)) (obs : Fin n → ℝ) : ℝ :=
  match firstLive ord U with
  | none => stopVal inst U obs
  | some i =>
      if _hi : i ∈ U then
        max (stopVal inst U obs)
          (((inst.boxes i).support.map fun pv =>
            pv.1 * bellmanO1 inst ord (U.erase i) (Function.update obs i pv.2)).sum -
            (inst.boxes i).cost)
      else stopVal inst U obs
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (by assumption)

theorem evalO1_le_bellmanO1 {n : ℕ} (inst : Instance n) (ord : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U),
      IsSingleOrder ord π → ∀ obs, evalPolicy inst π obs ≤ bellmanO1 inst ord U obs
  | U, .stop So Sc ho hc hh ht, _, obs => by
      have hs := stopVal_ge inst obs ho hc hh ht
      unfold bellmanO1
      cases firstLive ord U with
      | none => exact hs
      | some i =>
          by_cases hi : i ∈ U
          · simp only [hi, ↓reduceDIte]
            exact le_max_of_le_left hs
          · simp only [hi, ↓reduceDIte]
            exact hs
  | U, .inspect i hi cont, ⟨hfl, hcont⟩, obs => by
      have hind : ∀ pv ∈ (inst.boxes i).support,
          pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤
            pv.1 * bellmanO1 inst ord (U.erase i) (Function.update obs i pv.2) := by
        intro pv hpv
        exact mul_le_mul_of_nonneg_left
          (evalO1_le_bellmanO1 inst ord (cont pv.2) (hcont pv.2) (Function.update obs i pv.2))
          ((inst.boxes i).prob_nonneg pv hpv)
      have hsum := list_sum_map_le (inst.boxes i).support hind
      unfold bellmanO1
      rw [hfl]
      simp only [hi, ↓reduceDIte]
      exact le_max_of_le_right (sub_le_sub_right hsum _)
termination_by U _ _ _ => U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi

/-- Two-order switching Bellman value `F_{ord₁, ord₂}(U, obs)`. -/
def bellmanO2 {n : ℕ} (inst : Instance n) (ord₁ ord₂ : List (Fin n))
    (U : Finset (Fin n)) (obs : Fin n → ℝ) : ℝ :=
  match firstLive ord₁ U with
  | none => bellmanO1 inst ord₂ U obs
  | some i =>
      if _hi : i ∈ U then
        max (bellmanO1 inst ord₂ U obs)
          (((inst.boxes i).support.map fun pv =>
            pv.1 * bellmanO2 inst ord₁ ord₂ (U.erase i) (Function.update obs i pv.2)).sum -
            (inst.boxes i).cost)
      else bellmanO1 inst ord₂ U obs
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (by assumption)

theorem evalO2_le_bellmanO2 {n : ℕ} (inst : Instance n) (ord₁ ord₂ : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U),
      IsTwoOrder ord₁ ord₂ π → ∀ obs, evalPolicy inst π obs ≤ bellmanO2 inst ord₁ ord₂ U obs := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind m ih =>
    intro π hπ obs
    have hO1_le_O2 : ∀ V obs', bellmanO1 inst ord₂ V obs' ≤ bellmanO2 inst ord₁ ord₂ V obs' := by
      intro V obs'
      unfold bellmanO2
      cases firstLive ord₁ V with
      | none => exact le_rfl
      | some i =>
          by_cases hi : i ∈ V
          · simp only [hi, ↓reduceDIte]; exact le_max_left _ _
          · simp only [hi, ↓reduceDIte]; exact le_rfl
    unfold IsTwoOrder at hπ
    rcases hπ with h2 | h1
    · exact (evalO1_le_bellmanO1 inst ord₂ π h2 obs).trans (hO1_le_O2 U obs)
    · cases π with
      | stop So Sc ho hc hh ht =>
          have hs := stopVal_ge inst obs ho hc hh ht
          have hs2 : stopVal inst U obs ≤ bellmanO1 inst ord₂ U obs := by
            unfold bellmanO1
            cases firstLive ord₂ U with
            | none => exact le_rfl
            | some i =>
                by_cases hi : i ∈ U
                · simp only [hi, ↓reduceDIte]; exact le_max_left _ _
                · simp only [hi, ↓reduceDIte]; exact le_rfl
          exact (hs.trans hs2).trans (hO1_le_O2 U obs)
      | inspect i hi cont =>
          rcases h1 with ⟨hfl, hcont⟩
          have hlt : (U.erase i).card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hi
          have hind : ∀ pv ∈ (inst.boxes i).support,
              pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤
                pv.1 * bellmanO2 inst ord₁ ord₂ (U.erase i) (Function.update obs i pv.2) := by
            intro pv hpv
            exact mul_le_mul_of_nonneg_left
              (ih (U.erase i).card hlt rfl (cont pv.2) (hcont pv.2)
                (Function.update obs i pv.2))
              ((inst.boxes i).prob_nonneg pv hpv)
          have hsum := list_sum_map_le (inst.boxes i).support hind
          unfold bellmanO2
          rw [hfl]
          simp only [hi, ↓reduceDIte]
          exact le_max_of_le_right (sub_le_sub_right hsum _)

/-- Menu-of-`r`-orders Bellman value. -/
def bellmanMenu {n r : ℕ} (inst : Instance n) (ords : Fin r → List (Fin n))
    (U : Finset (Fin n)) (obs : Fin n → ℝ) : ℝ :=
  let active := Finset.univ.filter fun j : Fin r => (firstLive (ords j) U).isSome
  if hact : active.Nonempty then
    max (stopVal inst U obs)
      (active.sup' hact fun j =>
        match firstLive (ords j) U with
        | none => stopVal inst U obs
        | some i =>
            if _hi : i ∈ U then
              ((inst.boxes i).support.map fun pv =>
                pv.1 * bellmanMenu inst ords (U.erase i) (Function.update obs i pv.2)).sum -
                (inst.boxes i).cost
            else stopVal inst U obs)
  else stopVal inst U obs
termination_by U.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (by assumption)

/-- Expectation over a list of independent boxes starting from `obs`. -/
def sampleList {n : ℕ} (inst : Instance n) : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f, obs => f obs
  | i :: rest, f, obs =>
      ((inst.boxes i).support.map fun pv =>
        pv.1 * sampleList inst rest f (Function.update obs i pv.2)).sum

theorem sampleList_mono {n : ℕ} (inst : Instance n) (L : List (Fin n))
    {f g : (Fin n → ℝ) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) (obs : Fin n → ℝ) :
    sampleList inst L f obs ≤ sampleList inst L g obs := by
  induction L generalizing obs with
  | nil => exact hfg obs
  | cons i rest ih =>
      unfold sampleList
      apply list_sum_map_le
      intro pv hpv
      exact mul_le_mul_of_nonneg_left (ih (Function.update obs i pv.2))
        ((inst.boxes i).prob_nonneg pv hpv)

theorem sampleList_add {n : ℕ} (inst : Instance n) (L : List (Fin n))
    (f g : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst L (fun ω => f ω + g ω) obs =
      sampleList inst L f obs + sampleList inst L g obs := by
  induction L generalizing obs with
  | nil => simp [sampleList]
  | cons i rest ih =>
      unfold sampleList
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * sampleList inst rest (fun ω => f ω + g ω) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
          pv.1 * sampleList inst rest f (Function.update obs i pv.2) +
          pv.1 * sampleList inst rest g (Function.update obs i pv.2)) := by
        apply List.map_congr_left
        intro pv _
        rw [ih, mul_add]
      rw [hmap]
      induction (inst.boxes i).support with
      | nil => simp
      | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring

theorem sampleList_smul {n : ℕ} (inst : Instance n) (L : List (Fin n))
    (c : ℝ) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst L (fun ω => c * f ω) obs = c * sampleList inst L f obs := by
  induction L generalizing obs with
  | nil => simp [sampleList]
  | cons i rest ih =>
      unfold sampleList
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * sampleList inst rest (fun ω => c * f ω) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
          c * (pv.1 * sampleList inst rest f (Function.update obs i pv.2))) := by
        apply List.map_congr_left
        intro pv _
        rw [ih]; ring
      rw [hmap]
      induction (inst.boxes i).support with
      | nil => simp
      | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring

theorem sampleList_const {n : ℕ} (inst : Instance n) (L : List (Fin n)) (c : ℝ) (obs : Fin n → ℝ) :
    sampleList inst L (fun _ => c) obs = c := by
  induction L generalizing obs with
  | nil => simp [sampleList]
  | cons i rest ih =>
      unfold sampleList
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * sampleList inst rest (fun _ => c) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv => pv.1 * c) := by
        apply List.map_congr_left
        intro pv _
        rw [ih]
      rw [hmap]
      have hsum : ((inst.boxes i).support.map fun pv => pv.1 * c).sum =
          ((inst.boxes i).support.map Prod.fst).sum * c := by
        induction (inst.boxes i).support with
        | nil => simp
        | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
      rw [hsum, (inst.boxes i).prob_sum, one_mul]

/-- Exact expected utility of a fixed inspection sample `M : Finset (Fin n)`. -/
def fixedSampleVal {n : ℕ} (inst : Instance n) (M : Finset (Fin n)) : ℝ :=
  sampleList inst M.toList (fun ω => stopVal inst (Finset.univ \ M) ω) (fun _ => 0) -
    ∑ i ∈ M, (inst.boxes i).cost

/-! ## 4. Sharp Closed-Claim Budget Theorem -/

/-- Replace the closed selection `S_closed` of a policy tree by its `r` largest-mean boxes. -/
def truncateClosed {n k h : ℕ} (inst : Instance n) (r : ℕ) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Policy n k r U
  | _, .stop S_open S_closed ho hc _ ht =>
      let ordSc := (S_closed.toList.mergeSort (fun a b => decide ((inst.boxes b).mean ≤ (inst.boxes a).mean)))
      let S_closed' := (ordSc.take r).toFinset
      have hsub : S_closed' ⊆ S_closed := by
        intro x hx
        have hx1 : x ∈ ordSc.take r := List.mem_toFinset.mp hx
        have hx2 : x ∈ ordSc := List.mem_of_mem_take hx1
        have hx3 : x ∈ S_closed.toList :=
          ((List.mergeSort_perm S_closed.toList _).mem_iff).mp hx2
        exact Finset.mem_toList.mp hx3
      have hcard : S_closed'.card ≤ r := by
        calc S_closed'.card
            ≤ (ordSc.take r).length := List.toFinset_card_le _
          _ ≤ r := List.length_take_le _ _
      .stop S_open S_closed' ho (hsub.trans hc) hcard
        (le_trans (Nat.add_le_add_left (Finset.card_le_card hsub) _) ht)
  | _, .inspect i hi cont => .inspect i hi (fun v => truncateClosed inst r (cont v))

/-- List of all box indices sorted in nonincreasing order of prior mean. -/
def sortedMeanIdx {n : ℕ} (inst : Instance n) : List (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.mergeSort
    (fun a b => decide ((inst.boxes b).mean ≤ (inst.boxes a).mean))

/-- Sum of the `r+1`-th through `h`-th largest means (zero-padded). -/
def tailMeanSum {n : ℕ} (inst : Instance n) (r h : ℕ) : ℝ :=
  (((sortedMeanIdx inst).drop r).take (h - r) |>.map fun i => (inst.boxes i).mean).sum

/-- Sum of the `m` largest means (zero-padded). -/
def topMeanSum {n : ℕ} (inst : Instance n) (m : ℕ) : ℝ :=
  (((sortedMeanIdx inst).take m).map fun i => (inst.boxes i).mean).sum

theorem sortedMeanIdx_pairwise {n : ℕ} (inst : Instance n) :
    List.Pairwise (fun a b => (inst.boxes b).mean ≤ (inst.boxes a).mean) (sortedMeanIdx inst) := by
  unfold sortedMeanIdx
  have hpw := List.pairwise_mergeSort
    (le := fun a b : Fin n => decide ((inst.boxes b).mean ≤ (inst.boxes a).mean))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      by_cases h : (inst.boxes b).mean ≤ (inst.boxes a).mean
      · simp [h]
      · have h' : (inst.boxes a).mean ≤ (inst.boxes b).mean := le_of_not_ge h
        simp [h'])
    (Finset.univ : Finset (Fin n)).toList
  exact hpw.imp (fun {a b} h => of_decide_eq_true h)

theorem sortedMeanIdx_perm {n : ℕ} (inst : Instance n) :
    (sortedMeanIdx inst).Perm (Finset.univ : Finset (Fin n)).toList :=
  List.mergeSort_perm _ _

theorem pairwise_getElem_antitone {α : Type*} (f : α → ℝ) {M : List α}
    (hpw : List.Pairwise (fun a b => f b ≤ f a) M) :
    ∀ {i j : ℕ} (hi : i < M.length) (hj : j < M.length), i ≤ j → f M[j] ≤ f M[i] := by
  intro i j hi hj hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  · exact le_rfl

theorem sublist_getElem_le {α : Type*} (f : α → ℝ) :
    ∀ {L M : List α}, List.Sublist L M → List.Pairwise (fun a b => f b ≤ f a) M →
      ∀ (k : ℕ) (hkL : k < L.length),
        ∃ (hkM : k < M.length), f L[k] ≤ f M[k] := by
  intro L M hsub hpw
  induction hsub with
  | slnil => intro k hk; simp at hk
  | @cons L' M' a hsub ih =>
      intro k hkL
      have hpw' := (List.pairwise_cons.mp hpw).2
      have hhead := (List.pairwise_cons.mp hpw).1
      obtain ⟨hkM', hle'⟩ := ih hpw' k hkL
      refine ⟨Nat.lt_succ_of_lt hkM', ?_⟩
      cases k with
      | zero =>
          exact le_trans hle' (hhead M'[0] (List.getElem_mem hkM'))
      | succ k' =>
          have hle_prev : f M'[k' + 1] ≤ f M'[k'] := by
            have hpw_ge := List.pairwise_iff_getElem.mp hpw'
            exact hpw_ge k' (k' + 1) (Nat.lt_of_succ_lt hkM') hkM' (Nat.lt_succ_self k')
          exact le_trans hle' hle_prev
  | @cons_cons L' M' a hsub ih =>
      intro k hkL
      have hpw' := (List.pairwise_cons.mp hpw).2
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, le_rfl⟩
      | succ k' =>
          obtain ⟨hkM', hle'⟩ := ih hpw' k' (Nat.lt_of_succ_lt_succ hkL)
          exact ⟨Nat.succ_lt_succ hkM', hle'⟩

theorem list_map_sum_eq_range {α : Type*} (f : α → ℝ) (K : List α) :
    (K.map f).sum = ∑ k ∈ Finset.range K.length, if _h : k < K.length then f K[k] else 0 := by
  induction K with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [add_comm, dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ _)),
        List.getElem_cons_zero, ih]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < t.length := Finset.mem_range.mp hk
      simp [hk', Nat.succ_lt_succ hk']

theorem sublist_drop_take_sum_le {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {L M : List α} (hsub : List.Sublist L M) (hpw : List.Pairwise (fun a b => f b ≤ f a) M)
    (r m : ℕ) :
    (((L.drop r).take m).map f).sum ≤ (((M.drop r).take m).map f).sum := by
  have hlen : ((L.drop r).take m).length ≤ ((M.drop r).take m).length := by
    simp only [List.length_take, List.length_drop]
    have := hsub.length_le
    omega
  rw [list_map_sum_eq_range, list_map_sum_eq_range]
  have h1 : (∑ k ∈ Finset.range ((L.drop r).take m).length,
      if _h : k < ((L.drop r).take m).length then f ((L.drop r).take m)[k] else 0) ≤
      (∑ k ∈ Finset.range ((L.drop r).take m).length,
      if _h : k < ((M.drop r).take m).length then f ((M.drop r).take m)[k] else 0) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkL : k < ((L.drop r).take m).length := Finset.mem_range.mp hk
    have hkM : k < ((M.drop r).take m).length := lt_of_lt_of_le hkL hlen
    rw [dite_eq_left_of_eq_true (eq_true hkL), dite_eq_left_of_eq_true (eq_true hkM)]
    have hkrL : r + k < L.length := by
      simp only [List.length_take, List.length_drop] at hkL; omega
    obtain ⟨_, hle⟩ := sublist_getElem_le f hsub hpw (r + k) hkrL
    have heqL : ((L.drop r).take m)[k] = L[r + k] := by
      rw [List.getElem_take, List.getElem_drop]
    have heqM : ((M.drop r).take m)[k] = M[r + k] := by
      rw [List.getElem_take, List.getElem_drop]
    rw [heqL, heqM]
    exact hle
  have h2 : (∑ k ∈ Finset.range ((L.drop r).take m).length,
      if _h : k < ((M.drop r).take m).length then f ((M.drop r).take m)[k] else 0) ≤
      (∑ k ∈ Finset.range ((M.drop r).take m).length,
      if _h : k < ((M.drop r).take m).length then f ((M.drop r).take m)[k] else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
    intro k _ _
    split_ifs
    · exact hf _
    · exact le_rfl
  exact h1.trans h2

/-- Replace the closed selection `S_closed` by its `r` largest-mean boxes according to `sortedMeanIdx`. -/
def truncateClosedOrdered {n k h : ℕ} (inst : Instance n) (r : ℕ) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → Policy n k r U
  | _, .stop S_open S_closed ho hc _ ht =>
      let ordSc := (sortedMeanIdx inst).filter (fun i => decide (i ∈ S_closed))
      let S_closed' := (ordSc.take r).toFinset
      have hsub : S_closed' ⊆ S_closed := by
        intro x hx
        have hx1 : x ∈ ordSc.take r := List.mem_toFinset.mp hx
        have hx2 : x ∈ ordSc := List.mem_of_mem_take hx1
        exact of_decide_eq_true (List.mem_filter.mp hx2).2
      have hcard : S_closed'.card ≤ r := by
        calc S_closed'.card
            ≤ (ordSc.take r).length := List.toFinset_card_le _
          _ ≤ r := List.length_take_le _ _
      .stop S_open S_closed' ho (hsub.trans hc) hcard
        (le_trans (Nat.add_le_add_left (Finset.card_le_card hsub) _) ht)
  | _, .inspect i hi cont => .inspect i hi (fun v => truncateClosedOrdered inst r (cont v))

theorem eval_sub_truncateClosed {n : ℕ} (inst : Instance n) (r : ℕ) (hr : r ≤ inst.h) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ),
      evalPolicy inst π obs -
        evalPolicy { inst with h := r, hh := hr.trans inst.hh } (truncateClosedOrdered inst r π) obs ≤
          tailMeanSum inst r inst.h
  | _, .stop S_open S_closed _ _ hh _, obs => by
      simp only [evalPolicy, truncateClosedOrdered]
      let ordSc := (sortedMeanIdx inst).filter (fun i => decide (i ∈ S_closed))
      let S_closed' := (ordSc.take r).toFinset
      have hnodup_all : (sortedMeanIdx inst).Nodup :=
        (sortedMeanIdx_perm inst).nodup_iff.mpr (Finset.nodup_toList _)
      have hnodup_ordSc : ordSc.Nodup := hnodup_all.filter _
      have hperm_take : (ordSc.take r).toFinset.toList.Perm (ordSc.take r) :=
        List.toFinset_toList (hnodup_ordSc.sublist (List.take_sublist _ _))
      have hfin_sum : ∀ (S : Finset (Fin n)) (g : Fin n → ℝ),
          ∑ j ∈ S, g j = (S.toList.map g).sum := by
        intro S g
        rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList S.val]
        simp [Finset.toList]
      have hdrop_eq : (∑ j ∈ S_closed, (inst.boxes j).mean) - (∑ j ∈ S_closed', (inst.boxes j).mean) =
          ((ordSc.drop r).map fun j => (inst.boxes j).mean).sum := by
        have hperm_Sc : ordSc.Perm S_closed.toList := by
          apply List.Perm.symm
          rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup_ordSc]
          intro x
          simp [ordSc, (sortedMeanIdx_perm inst).mem_iff]
        have hsum_Sc : ∑ j ∈ S_closed, (inst.boxes j).mean =
            (ordSc.map fun j => (inst.boxes j).mean).sum := by
          rw [hfin_sum S_closed]
          exact (hperm_Sc.map _).sum_eq.symm
        have hsum_Sc' : ∑ j ∈ S_closed', (inst.boxes j).mean =
            ((ordSc.take r).map fun j => (inst.boxes j).mean).sum := by
          rw [hfin_sum S_closed']
          exact (hperm_take.map _).sum_eq
        rw [hsum_Sc, hsum_Sc']
        have hsplit : (ordSc.map fun j => (inst.boxes j).mean).sum =
            ((ordSc.take r).map fun j => (inst.boxes j).mean).sum +
              ((ordSc.drop r).map fun j => (inst.boxes j).mean).sum := by
          rw [← List.sum_append, ← List.map_append, List.take_append_drop]
        linarith
      have hdrop_take : ordSc.drop r = (ordSc.drop r).take (inst.h - r) := by
        have hlen : (ordSc.drop r).length ≤ inst.h - r := by
          have hord_len : ordSc.length = S_closed.card := by
            have hperm_Sc : ordSc.Perm S_closed.toList := by
              rw [List.perm_ext_iff_of_nodup hnodup_ordSc (Finset.nodup_toList _)]
              intro x; simp [ordSc, (sortedMeanIdx_perm inst).mem_iff]
            rw [hperm_Sc.length_eq, Finset.length_toList]
          rw [List.length_drop, hord_len]
          omega
        exact (List.take_of_length_le hlen).symm
      have htail := sublist_drop_take_sum_le (fun i => (inst.boxes i).mean)
        (fun i => (inst.boxes i).mean_nonneg)
        (List.filter_sublist : List.Sublist ordSc (sortedMeanIdx inst))
        (sortedMeanIdx_pairwise inst) r (inst.h - r)
      have hdiff : ∑ j ∈ S_closed, (inst.boxes j).mean - ∑ j ∈ S_closed', (inst.boxes j).mean ≤
          tailMeanSum inst r inst.h := by
        rw [hdrop_eq, hdrop_take]
        exact htail
      change ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean -
          (∑ i ∈ S_open, obs i + ∑ j ∈ S_closed', (inst.boxes j).mean) ≤ tailMeanSum inst r inst.h
      linarith
  | _, .inspect i _ cont, obs => by
      simp only [evalPolicy, truncateClosedOrdered]
      have hind : ∀ pv ∈ (inst.boxes i).support,
          pv.1 * (evalPolicy inst (cont pv.2) (Function.update obs i pv.2) -
            evalPolicy { inst with h := r, hh := hr.trans inst.hh }
              (truncateClosedOrdered inst r (cont pv.2)) (Function.update obs i pv.2)) ≤
            pv.1 * tailMeanSum inst r inst.h := by
        intro pv hpv
        exact mul_le_mul_of_nonneg_left
          (eval_sub_truncateClosed inst r hr (cont pv.2) (Function.update obs i pv.2))
          ((inst.boxes i).prob_nonneg pv hpv)
      have hsum := list_sum_map_le (inst.boxes i).support hind
      have hdiff_gen : ∀ (L : List (ℝ × ℝ)) (f g : (ℝ × ℝ) → ℝ),
          (L.map fun pv => pv.1 * f pv).sum - (L.map fun pv => pv.1 * g pv).sum =
            (L.map fun pv => pv.1 * (f pv - g pv)).sum := by
        intro L f g
        induction L with
        | nil => simp
        | cons a t iht => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
            List.sum_cons, List.sum_cons, ← iht]; ring
      have hdiff_map := hdiff_gen (inst.boxes i).support
        (fun pv => evalPolicy inst (cont pv.2) (Function.update obs i pv.2))
        (fun pv => evalPolicy { inst with h := r, hh := hr.trans inst.hh }
          (truncateClosedOrdered inst r (cont pv.2)) (Function.update obs i pv.2))
      have hconst : ((inst.boxes i).support.map fun pv => pv.1 * tailMeanSum inst r inst.h).sum =
          tailMeanSum inst r inst.h := by
        have h1 : ((inst.boxes i).support.map fun pv => pv.1 * tailMeanSum inst r inst.h).sum =
            ((inst.boxes i).support.map Prod.fst).sum * tailMeanSum inst r inst.h := by
          induction (inst.boxes i).support with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [h1, (inst.boxes i).prob_sum, one_mul]
      linarith

/-- Budget Theorem (additive form): `V_h - V_r ≤ ∑_{j = r+1}^h μ_{(j)}`. -/
theorem budget_diff_le {n : ℕ} (inst : Instance n) (r : ℕ) (hr : r ≤ inst.h) :
    optV inst - optV { inst with h := r, hh := hr.trans inst.hh } ≤ tailMeanSum inst r inst.h := by
  obtain ⟨π, hπ⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
  have hle := eval_sub_truncateClosed inst r hr π (fun _ => 0)
  have htr := evalPolicy_le_bellmanV { inst with h := r, hh := hr.trans inst.hh }
    (truncateClosedOrdered inst r π) (fun _ => 0)
  unfold optV
  linarith

theorem topMeanSum_le_optV {n : ℕ} (inst : Instance n) :
    topMeanSum inst inst.h ≤ optV inst := by
  let S := ((sortedMeanIdx inst).take inst.h).toFinset
  have hcard : S.card ≤ inst.h :=
    le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
  have hnodup : ((sortedMeanIdx inst).take inst.h).Nodup :=
    ((sortedMeanIdx_perm inst).nodup_iff.mpr (Finset.nodup_toList _)).sublist (List.take_sublist _ _)
  have hsum : ∑ j ∈ S, (inst.boxes j).mean = topMeanSum inst inst.h := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList S.val]
    simp only [Multiset.map_coe, Multiset.sum_coe]
    exact ((List.toFinset_toList hnodup).map _).sum_eq
  let π : Policy n inst.k inst.h Finset.univ :=
    .stop ∅ S (by simp) (Finset.subset_univ _) hcard (by simpa using hcard.trans inst.hh)
  have hev := evalPolicy_le_bellmanV inst π (fun _ => 0)
  unfold optV
  simpa [evalPolicy, π, hsum] using hev

theorem tail_mul_le_top {n : ℕ} (inst : Instance n) (r : ℕ) (hr : r ≤ inst.h) :
    (inst.h : ℝ) * tailMeanSum inst r inst.h ≤ ((inst.h - r : ℕ) : ℝ) * topMeanSum inst inst.h := by
  have hsplit : topMeanSum inst inst.h = topMeanSum inst r + tailMeanSum inst r inst.h := by
    unfold topMeanSum tailMeanSum
    rw [← List.sum_append, ← List.map_append]
    congr 1
    have htake : ((sortedMeanIdx inst).take r ++ ((sortedMeanIdx inst).drop r).take (inst.h - r)) =
        (sortedMeanIdx inst).take inst.h := by
      have : inst.h = r + (inst.h - r) := (Nat.add_sub_of_le hr).symm
      conv_rhs => rw [this, List.take_add]
    rw [htake]
  rw [hsplit]
  have hcore : (r : ℝ) * tailMeanSum inst r inst.h ≤ ((inst.h - r : ℕ) : ℝ) * topMeanSum inst r := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.cast_zero, zero_mul, Nat.sub_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      unfold topMeanSum
      apply List.sum_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (inst.boxes i).mean_nonneg
    · by_cases hlen : (sortedMeanIdx inst).length ≤ r
      · have hdrop : (sortedMeanIdx inst).drop r = [] := List.drop_eq_nil_of_le hlen
        have htail0 : tailMeanSum inst r inst.h = 0 := by simp [tailMeanSum, hdrop]
        rw [htail0, mul_zero]
        apply mul_nonneg (Nat.cast_nonneg _)
        unfold topMeanSum
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact (inst.boxes i).mean_nonneg
      · have hrlt : r < (sortedMeanIdx inst).length := Nat.lt_of_not_ge hlen
        let m := (sortedMeanIdx inst)[r]
        have hupper : ∀ j ∈ ((sortedMeanIdx inst).drop r).take (inst.h - r),
            (inst.boxes j).mean ≤ (inst.boxes m).mean := by
          intro j hj
          have hj_drop : j ∈ (sortedMeanIdx inst).drop r := List.mem_of_mem_take hj
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj_drop
          have hrt : r + t < (sortedMeanIdx inst).length := by
            rw [List.length_drop] at ht; omega
          rw [List.getElem_drop]
          exact pairwise_getElem_antitone (fun i => (inst.boxes i).mean)
            (sortedMeanIdx_pairwise inst) hrlt hrt (Nat.le_add_right r t)
        have hlower : ∀ i ∈ (sortedMeanIdx inst).take r,
            (inst.boxes m).mean ≤ (inst.boxes i).mean := by
          intro i hi
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi
          rw [List.getElem_take]
          have htr : t < r := lt_of_lt_of_le ht (List.length_take_le _ _)
          exact pairwise_getElem_antitone (fun i => (inst.boxes i).mean)
            (sortedMeanIdx_pairwise inst) (lt_trans htr hrlt) hrlt (Nat.le_of_lt htr)
        have htail_le : tailMeanSum inst r inst.h ≤ ((inst.h - r : ℕ) : ℝ) * (inst.boxes m).mean := by
          have h1 : (((sortedMeanIdx inst).drop r).take (inst.h - r) |>.map fun j => (inst.boxes j).mean).sum ≤
              ((((sortedMeanIdx inst).drop r).take (inst.h - r)).length : ℝ) * (inst.boxes m).mean := by
            have := list_sum_map_le (((sortedMeanIdx inst).drop r).take (inst.h - r))
              (fun j hj => hupper j hj)
            simpa using this
          have hlen2 : (((sortedMeanIdx inst).drop r).take (inst.h - r)).length ≤ inst.h - r :=
            List.length_take_le _ _
          exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen2) (inst.boxes m).mean_nonneg)
        have htop_ge : (r : ℝ) * (inst.boxes m).mean ≤ topMeanSum inst r := by
          have h1 : (((sortedMeanIdx inst).take r).length : ℝ) * (inst.boxes m).mean ≤
              (((sortedMeanIdx inst).take r).map fun i => (inst.boxes i).mean).sum := by
            have := list_sum_map_le ((sortedMeanIdx inst).take r) (fun i hi => hlower i hi)
            simpa using this
          have hlen2 : ((sortedMeanIdx inst).take r).length = r :=
            List.length_take_of_le (le_of_lt hrlt)
          rw [hlen2] at h1
          exact h1
        calc (r : ℝ) * tailMeanSum inst r inst.h
            ≤ (r : ℝ) * (((inst.h - r : ℕ) : ℝ) * (inst.boxes m).mean) :=
                mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg _)
          _ = ((inst.h - r : ℕ) : ℝ) * ((r : ℝ) * (inst.boxes m).mean) := by ring
          _ ≤ ((inst.h - r : ℕ) : ℝ) * topMeanSum inst r :=
                mul_le_mul_of_nonneg_left htop_ge (Nat.cast_nonneg _)
  have hcast : ((inst.h : ℝ)) = (r : ℝ) + ((inst.h - r : ℕ) : ℝ) := by
    norm_cast; exact (Nat.add_sub_of_le hr).symm
  rw [hcast] at *
  nlinarith

/-- Budget Theorem (ratio form): for `0 ≤ r ≤ h ≤ k` (`h > 0`), `(r / h) * V_h ≤ V_r`. -/
theorem budget_ratio_ge {n : ℕ} (inst : Instance n) (r : ℕ) (hr : r ≤ inst.h) (hh0 : 0 < inst.h) :
    ((r : ℝ) / (inst.h : ℝ)) * optV inst ≤
      optV { inst with h := r, hh := hr.trans inst.hh } := by
  have hdiff := budget_diff_le inst r hr
  have htop := topMeanSum_le_optV inst
  have htail := tail_mul_le_top inst r hr
  have hpos : (0 : ℝ) < (inst.h : ℝ) := Nat.cast_pos.mpr hh0
  have hcast : ((inst.h : ℝ)) = (r : ℝ) + ((inst.h - r : ℕ) : ℝ) := by
    norm_cast; exact (Nat.add_sub_of_le hr).symm
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h_ih : (inst.h : ℝ) * (optV inst - optV { inst with h := r, hh := hr.trans inst.hh }) ≤
      (inst.h : ℝ) * tailMeanSum inst r inst.h :=
    mul_le_mul_of_nonneg_left hdiff (le_of_lt hpos)
  have h_top : ((inst.h - r : ℕ) : ℝ) * topMeanSum inst inst.h ≤
      ((inst.h - r : ℕ) : ℝ) * optV inst :=
    mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg _)
  have hcomb : (inst.h : ℝ) * (optV inst - optV { inst with h := r, hh := hr.trans inst.hh }) ≤
      ((inst.h - r : ℕ) : ℝ) * optV inst :=
    h_ih.trans (htail.trans h_top)
  rw [hcast] at hcomb ⊢
  linarith

/-- Deterministic box of prize `1` and cost `2` (used for sharpness of `r/h`). -/
def unitCost2Box : Box where
  cost := 2
  support := [(1, 1)]
  cost_nonneg := by norm_num
  prob_nonneg := by intro pv hpv; simp at hpv; rcases hpv with rfl; norm_num
  prize_nonneg := by intro pv hpv; simp at hpv; rcases hpv with rfl; norm_num
  prob_sum := by simp

/-- `k` identical `unitCost2Box` boxes with budget `h ≤ k`. -/
def unitCost2Inst (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) : Instance k where
  boxes := fun _ => unitCost2Box
  k := k
  h := h
  hk := hk
  hh := hh

theorem evalPolicy_unitCost2_le (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) :
    ∀ {U : Finset (Fin k)} (π : Policy k k h U) (obs : Fin k → ℝ),
      (∀ i ∈ Finset.univ \ U, obs i = 1) →
      evalPolicy (unitCost2Inst k h hk hh) π obs ≤ (h : ℝ) + (Finset.univ \ U).card := by
  intro U π
  induction π with
  | @stop U S_open S_closed ho _ hch _ =>
      intro obs hobs
      simp only [evalPolicy, unitCost2Inst]
      have hopen : ∑ i ∈ S_open, obs i = (S_open.card : ℝ) := by
        calc ∑ i ∈ S_open, obs i = ∑ _i ∈ S_open, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => hobs i (ho hi)
          _ = (S_open.card : ℝ) := by simp
      have hmean : unitCost2Box.mean = 1 := by simp [Box.mean, unitCost2Box]
      have hclosed : ∑ _j ∈ S_closed, unitCost2Box.mean = (S_closed.card : ℝ) := by
        simp [hmean]
      have hoc : (S_open.card : ℝ) ≤ ((Finset.univ \ U).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card ho)
      have hcc : (S_closed.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hch
      linarith
  | @inspect U i hi cont ih =>
      intro obs hobs
      simp only [evalPolicy, unitCost2Inst]
      have hnext : ∀ j ∈ Finset.univ \ U.erase i, Function.update obs i 1 j = 1 := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          apply hobs
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and, not_and] at hj ⊢
          intro hju
          exact hj hji hju
      have ih1 := ih 1 (Function.update obs i 1) hnext
      have hcard : (Finset.univ \ U.erase i).card = (Finset.univ \ U).card + 1 := by
        have hsub : Finset.univ \ U.erase i = insert i (Finset.univ \ U) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_insert,
            true_and, not_and]; tauto
        have hni : i ∉ Finset.univ \ U := by simp [hi]
        rw [hsub, Finset.card_insert_of_notMem hni]
      have hcost : unitCost2Box.cost = 2 := rfl
      have hsupp : unitCost2Box.support = [(1, 1)] := rfl
      rw [hsupp]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, hcost]
      rw [hcard, Nat.cast_add, Nat.cast_one] at ih1
      change evalPolicy (unitCost2Inst k h hk hh) (cont 1) (Function.update obs i 1) - 2 ≤
        (h : ℝ) + (Finset.univ \ U).card
      linarith

/-- Sharpness of Budget Theorem: `optV (unitCost2Inst k h) = h` for all `0 ≤ h ≤ k`. -/
theorem budget_ratio_tight (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) :
    optV (unitCost2Inst k h hk hh) = (h : ℝ) := by
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := bellmanV_attained (unitCost2Inst k h hk hh) Finset.univ (fun _ => 0)
    have hle := evalPolicy_unitCost2_le k h hk hh π (fun _ => 0) (by simp)
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero] at hle
    unfold optV
    linarith
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (by simpa using hh)
    let π : Policy k k h Finset.univ :=
      .stop ∅ S (by simp) hSsub (by rw [hScard]) (by simp [hScard, hh])
    have hev := evalPolicy_le_bellmanV (unitCost2Inst k h hk hh) π (fun _ => 0)
    have hmean : unitCost2Box.mean = 1 := by simp [Box.mean, unitCost2Box]
    have hval : evalPolicy (unitCost2Inst k h hk hh) π (fun _ => 0) = (h : ℝ) := by
      simp [evalPolicy, π, unitCost2Inst, hmean, hScard]
    unfold optV
    linarith

/-! ## 5. Weitzman's Theorem, Capped Upper Bound, and Predesignated Reserve Theorem -/

def listMax (l : List ℝ) : ℝ := l.foldr max 0

theorem le_listMax {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)

theorem listMax_nonneg (l : List ℝ) : 0 ≤ listMax l := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih => exact ih.trans (le_max_right _ _)

/-- Every finite-support box admits a reservation value `σ` solving `E[(v - σ)^+] = cost`. -/
theorem exists_resVal (b : Box) : ∃ σ : ℝ, b.HasResVal σ := by
  let M : ℝ := listMax (b.support.map Prod.snd)
  have hlo : -b.cost ≤ M := by
    have h1 : -b.cost ≤ 0 := neg_nonpos.mpr b.cost_nonneg
    exact h1.trans (listMax_nonneg _)
  have hcont : ContinuousOn b.surplus (Set.Icc (-b.cost) M) := by
    apply Continuous.continuousOn
    unfold Box.surplus
    apply continuous_list_sum
    intro pv _
    exact continuous_const.mul (Continuous.max (continuous_const.sub continuous_id) continuous_const)
  have hM : b.surplus M = 0 := by
    unfold Box.surplus
    have hzero : (b.support.map fun pv => pv.1 * max (pv.2 - M) 0) =
        b.support.map fun _ => (0 : ℝ) := by
      apply List.map_congr_left
      intro pv hpv
      have hle : pv.2 ≤ M := le_listMax (List.mem_map.mpr ⟨pv, hpv, rfl⟩)
      simp [max_eq_right (sub_nonpos.mpr hle)]
    rw [hzero]
    induction b.support with
    | nil => simp
    | cons _ t ih => rw [List.map_cons, List.sum_cons, ih, add_zero]
  have hneg : b.cost ≤ b.surplus (-b.cost) := by
    unfold Box.surplus
    have hge : ∀ pv ∈ b.support, pv.1 * b.cost ≤ pv.1 * max (pv.2 - (-b.cost)) 0 := by
      intro pv hpv
      apply mul_le_mul_of_nonneg_left _ (b.prob_nonneg pv hpv)
      have hv : 0 ≤ pv.2 := b.prize_nonneg pv hpv
      exact le_trans (by linarith) (le_max_left _ _)
    have hsum := list_sum_map_le b.support hge
    have hmul : (b.support.map fun pv => pv.1 * b.cost).sum = b.cost := by
      have h1 : (b.support.map fun pv => pv.1 * b.cost).sum =
          (b.support.map Prod.fst).sum * b.cost := by
        induction b.support with
        | nil => simp
        | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [h1, b.prob_sum, one_mul]
    linarith
  have hmem : b.cost ∈ Set.Icc (b.surplus M) (b.surplus (-b.cost)) :=
    ⟨by rw [hM]; exact b.cost_nonneg, hneg⟩
  obtain ⟨σ, _, hσ⟩ := intermediate_value_Icc' hlo hcont hmem
  exact ⟨σ, hσ⟩

/-- Capped evaluation of a policy tree: replaces observed prizes by `Z_i = max 0 (min v_i σ_i)` and drops costs. -/
def evalCapped {n : ℕ} (inst : Instance n) (σ : Fin n → ℝ) :
    ∀ {U : Finset (Fin n)}, Policy n inst.k inst.h U → (Fin n → ℝ) → ℝ
  | _, .stop S_open S_closed _ _ _ _, obs =>
      ∑ i ∈ S_open, Box.clippedCap (σ i) (obs i) + ∑ j ∈ S_closed, (inst.boxes j).mean
  | _, .inspect i _ cont, obs =>
      ((inst.boxes i).support.map fun pv =>
        pv.1 * evalCapped inst σ (cont pv.2) (Function.update obs i pv.2)).sum

theorem sub_clippedCap_le_max_sub (v σ : ℝ) (hv : 0 ≤ v) :
    v - Box.clippedCap σ v ≤ max (v - σ) 0 := by
  unfold Box.clippedCap
  by_cases hσ : σ ≤ 0
  · have hmin : min v σ = σ := min_eq_right (hσ.trans hv)
    rw [hmin, max_eq_left hσ, sub_zero]
    exact le_trans (by linarith) (le_max_left _ _)
  · have hσpos : 0 < σ := lt_of_not_ge hσ
    by_cases hvσ : v ≤ σ
    · rw [min_eq_left hvσ, max_eq_right hv, sub_self]
      exact le_max_right _ _
    · have hσv : σ ≤ v := le_of_not_ge hvσ
      rw [min_eq_right hσv, max_eq_right (le_of_lt hσpos)]
      exact le_max_left _ _

theorem evalPolicy_le_evalCapped_aux {n : ℕ} (inst : Instance n) (σ : Fin n → ℝ)
    (hres : ∀ i, (inst.boxes i).HasResVal (σ i)) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ),
      (∀ i ∈ Finset.univ \ U, 0 ≤ obs i) →
      evalPolicy inst π obs ≤
        evalCapped inst σ π obs + ∑ i ∈ Finset.univ \ U, max (obs i - σ i) 0
  | U, .stop S_open S_closed ho _ _ _, obs, hobs => by
      simp only [evalPolicy, evalCapped]
      have h1 : ∀ i ∈ S_open, obs i ≤ Box.clippedCap (σ i) (obs i) + max (obs i - σ i) 0 := by
        intro i hi
        have := sub_clippedCap_le_max_sub (obs i) (σ i) (hobs i (ho hi))
        linarith
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib] at h2
      have h3 : ∑ i ∈ S_open, max (obs i - σ i) 0 ≤
          ∑ i ∈ Finset.univ \ U, max (obs i - σ i) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg ho (fun _ _ _ => le_max_right _ _)
      linarith
  | U, .inspect i hi cont, obs, hobs => by
      simp only [evalPolicy, evalCapped]
      have hind : ∀ pv ∈ (inst.boxes i).support,
          pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤
            pv.1 * (evalCapped inst σ (cont pv.2) (Function.update obs i pv.2) +
              ∑ j ∈ Finset.univ \ U.erase i, max (Function.update obs i pv.2 j - σ j) 0) := by
        intro pv hpv
        refine mul_le_mul_of_nonneg_left ?_ ((inst.boxes i).prob_nonneg pv hpv)
        apply evalPolicy_le_evalCapped_aux inst σ hres
        intro j hj
        by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact (inst.boxes i).prize_nonneg pv hpv
        · rw [Function.update_of_ne hji]
          apply hobs
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and, not_and] at hj ⊢
          exact fun hju => hj hji hju
      have hsum := list_sum_map_le (inst.boxes i).support hind
      have hsplit_bank : ∀ pv : ℝ × ℝ,
          ∑ j ∈ Finset.univ \ U.erase i, max (Function.update obs i pv.2 j - σ j) 0 =
            max (pv.2 - σ i) 0 + ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0 := by
        intro pv
        have hsub : Finset.univ \ U.erase i = insert i (Finset.univ \ U) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_insert,
            true_and, not_and]; tauto
        have hni : i ∉ Finset.univ \ U := by simp [hi]
        rw [hsub, Finset.sum_insert hni, Function.update_self]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hni (h ▸ hj)
        rw [Function.update_of_ne hji]
      have hbreak : ((inst.boxes i).support.map fun pv =>
            pv.1 * (evalCapped inst σ (cont pv.2) (Function.update obs i pv.2) +
              ∑ j ∈ Finset.univ \ U.erase i, max (Function.update obs i pv.2 j - σ j) 0)).sum =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * evalCapped inst σ (cont pv.2) (Function.update obs i pv.2)).sum +
            (inst.boxes i).surplus (σ i) +
            ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0 := by
        have hmap : ((inst.boxes i).support.map fun pv =>
              pv.1 * (evalCapped inst σ (cont pv.2) (Function.update obs i pv.2) +
                ∑ j ∈ Finset.univ \ U.erase i, max (Function.update obs i pv.2 j - σ j) 0)) =
            (inst.boxes i).support.map fun pv =>
              pv.1 * evalCapped inst σ (cont pv.2) (Function.update obs i pv.2) +
              pv.1 * max (pv.2 - σ i) 0 +
              pv.1 * ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0 := by
          apply List.map_congr_left
          intro pv _
          rw [hsplit_bank pv]; ring
        rw [hmap]
        have hlin : ∀ (L : List (ℝ × ℝ)) (f g h : (ℝ × ℝ) → ℝ),
            (L.map fun x => f x + g x + h x).sum =
              (L.map f).sum + (L.map g).sum + (L.map h).sum := by
          intro L f g h
          induction L with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [hlin]
        have hconst : ((inst.boxes i).support.map fun pv =>
              pv.1 * ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0).sum =
            ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0 := by
          have h1 : ((inst.boxes i).support.map fun pv =>
                pv.1 * ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0).sum =
              ((inst.boxes i).support.map Prod.fst).sum *
                ∑ j ∈ Finset.univ \ U, max (obs j - σ j) 0 := by
            induction (inst.boxes i).support with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
          rw [h1, (inst.boxes i).prob_sum, one_mul]
        rw [hconst, Box.surplus]
      have hcost : (inst.boxes i).surplus (σ i) = (inst.boxes i).cost := hres i
      linarith

theorem evalPolicy_le_evalCapped {n : ℕ} (inst : Instance n) (σ : Fin n → ℝ)
    (hres : ∀ i, (inst.boxes i).HasResVal (σ i)) (π : Policy n inst.k inst.h Finset.univ) :
    evalPolicy inst π (fun _ => 0) ≤ evalCapped inst σ π (fun _ => 0) := by
  have h := evalPolicy_le_evalCapped_aux inst σ hres π (fun _ => 0) (by simp)
  simpa using h

/-- Outcome `(S_open, S_closed)` chosen by `π` on full prize realization `ω`. -/
def runPolicy {n k h : ℕ} :
    ∀ {U : Finset (Fin n)}, Policy n k h U → (Fin n → ℝ) → Finset (Fin n) × Finset (Fin n)
  | _, .stop S_open S_closed _ _ _ _, _ => (S_open, S_closed)
  | _, .inspect i _ cont, ω => runPolicy (cont (ω i)) ω

theorem runPolicy_spec {n k h : ℕ} :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U) (ω : Fin n → ℝ),
      let p := runPolicy π ω
      Disjoint p.1 p.2 ∧ p.2 ⊆ U ∧ p.2.card ≤ h ∧ p.1.card + p.2.card ≤ k
  | _, .stop _ _ ho hc hh ht, _ => by
      refine ⟨Finset.disjoint_left.mpr ?_, hc, hh, ht⟩
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (ho hx1)).2 (hc hx2)
  | _, .inspect i _ cont, ω => by
      have hsub := runPolicy_spec (cont (ω i)) ω
      exact ⟨hsub.1, hsub.2.1.trans (Finset.erase_subset _ _), hsub.2.2⟩

theorem sampleList_swap {n : ℕ} (inst : Instance n) (i j : Fin n) (hij : i ≠ j)
    (rest : List (Fin n)) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst (i :: j :: rest) f obs = sampleList inst (j :: i :: rest) f obs := by
  simp only [sampleList]
  have hmap1 : ((inst.boxes i).support.map fun pv =>
      pv.1 * ((inst.boxes j).support.map fun qw =>
        qw.1 * sampleList inst rest f (Function.update (Function.update obs i pv.2) j qw.2)).sum) =
      ((inst.boxes i).support.map fun pv =>
        ((inst.boxes j).support.map fun qw =>
          pv.1 * (qw.1 * sampleList inst rest f (Function.update (Function.update obs i pv.2) j qw.2))).sum) := by
    apply List.map_congr_left
    intro pv _
    induction (inst.boxes j).support with
    | nil => simp
    | cons a t iht => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← iht]; ring
  have hmap2 : ((inst.boxes j).support.map fun qw =>
      qw.1 * ((inst.boxes i).support.map fun pv =>
        pv.1 * sampleList inst rest f (Function.update (Function.update obs j qw.2) i pv.2)).sum) =
      ((inst.boxes j).support.map fun qw =>
        ((inst.boxes i).support.map fun pv =>
          pv.1 * (qw.1 * sampleList inst rest f (Function.update (Function.update obs i pv.2) j qw.2))).sum) := by
    apply List.map_congr_left
    intro qw _
    have hup : ∀ pv : ℝ × ℝ,
        Function.update (Function.update obs j qw.2) i pv.2 =
          Function.update (Function.update obs i pv.2) j qw.2 := by
      intro pv; exact Function.update_comm hij.symm _ _ obs
    have hmul : ((inst.boxes i).support.map fun pv =>
        pv.1 * sampleList inst rest f (Function.update (Function.update obs j qw.2) i pv.2)) =
        ((inst.boxes i).support.map fun pv =>
          pv.1 * sampleList inst rest f (Function.update (Function.update obs i pv.2) j qw.2)) := by
      apply List.map_congr_left; intro pv _; rw [hup pv]
    rw [hmul]
    induction (inst.boxes i).support with
    | nil => simp
    | cons a t iht => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← iht]; ring
  rw [hmap1, hmap2]
  clear hmap1 hmap2
  have hcomm : ∀ (L₁ L₂ : List (ℝ × ℝ)) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      (L₁.map fun x => (L₂.map fun y => g x y).sum).sum =
        (L₂.map fun y => (L₁.map fun x => g x y).sum).sum := by
    intro L₁ L₂ g
    induction L₁ with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        induction L₂ with
        | nil => simp
        | cons b s ihs => rw [List.map_cons, List.sum_cons, ← ihs, add_zero]
    | cons a t iht =>
        rw [List.map_cons, List.sum_cons, iht]
        clear iht
        induction L₂ with
        | nil => simp
        | cons b s ihs =>
            simp only [List.map_cons, List.sum_cons] at ihs ⊢
            linarith
  exact hcomm (inst.boxes i).support (inst.boxes j).support
    (fun pv qw => pv.1 * (qw.1 * sampleList inst rest f (Function.update (Function.update obs i pv.2) j qw.2)))

theorem sampleList_perm {n : ℕ} (inst : Instance n) {L₁ L₂ : List (Fin n)}
    (hperm : L₁.Perm L₂) (hnodup : L₁.Nodup) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst L₁ f obs = sampleList inst L₂ f obs := by
  induction hperm generalizing f obs with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
      simp only [sampleList]
      congr 1
      apply List.map_congr_left
      intro pv _
      rw [ih (List.nodup_cons.mp hnodup).2]
  | @swap x y l =>
      have hxy : y ≠ x := by
        intro h
        subst h
        exact (List.nodup_cons.mp hnodup).1 (by simp)
      exact sampleList_swap inst y x hxy l f obs
  | @trans l₁ l₂ l₃ h12 _ ih1 ih2 =>
      exact (ih1 hnodup f obs).trans (ih2 (h12.nodup_iff.mp hnodup) f obs)

theorem sampleList_erase_eq {n : ℕ} (inst : Instance n) {U : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ U) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst U.toList f obs =
      ((inst.boxes i).support.map fun pv =>
        pv.1 * sampleList inst (U.erase i).toList f (Function.update obs i pv.2)).sum := by
  have hperm : U.toList.Perm (i :: (U.erase i).toList) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList U)
      (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)]
    intro x
    simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hi]
    · simp [hxi]
  exact sampleList_perm inst hperm (Finset.nodup_toList U) f obs

theorem sampleList_congr_unused {n : ℕ} (inst : Instance n) (L : List (Fin n))
    (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ)
    (hunused : ∀ i ∈ L, ∀ ω v, f (Function.update ω i v) = f ω) :
    sampleList inst L f obs = f obs := by
  induction L generalizing obs with
  | nil => rfl
  | cons i rest ih =>
      simp only [sampleList]
      have hrest : ∀ pv : ℝ × ℝ, sampleList inst rest f (Function.update obs i pv.2) = f obs := by
        intro pv
        rw [ih (Function.update obs i pv.2) (fun j hj ω v => hunused j (by simp [hj]) ω v)]
        exact hunused i (by simp) obs pv.2
      have hmap : ((inst.boxes i).support.map fun pv =>
            pv.1 * sampleList inst rest f (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv => pv.1 * f obs) := by
        apply List.map_congr_left
        intro pv _; rw [hrest pv]
      rw [hmap]
      have hsum : ((inst.boxes i).support.map fun pv => pv.1 * f obs).sum =
          ((inst.boxes i).support.map Prod.fst).sum * f obs := by
        induction (inst.boxes i).support with
        | nil => simp
        | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
      rw [hsum, (inst.boxes i).prob_sum, one_mul]

theorem sampleList_congr_eq_on {n : ℕ} (inst : Instance n) (L : List (Fin n))
    (f g : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ)
    (heq : ∀ ω, (∀ j ∉ L, ω j = obs j) → f ω = g ω) :
    sampleList inst L f obs = sampleList inst L g obs := by
  induction L generalizing obs with
  | nil => exact heq obs (fun _ _ => rfl)
  | cons i rest ih =>
      simp only [sampleList]
      congr 1
      apply List.map_congr_left
      intro pv _
      congr 1
      apply ih
      intro ω hω
      apply heq
      intro j hj
      by_cases hji : j = i
      · subst hji; simp at hj
      · have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
        rw [hω j hjr, Function.update_of_ne hji]

theorem evalCapped_eq_sampleList {n : ℕ} (inst : Instance n) (σ : Fin n → ℝ) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ),
      evalCapped inst σ π obs =
        sampleList inst U.toList (fun ω =>
          let p := runPolicy π ω
          ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) obs
  | U, .stop S_open S_closed ho _ _ _, obs => by
      simp only [evalCapped, runPolicy]
      symm
      apply sampleList_congr_unused
      intro i hi ω _
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => by
        subst h
        exact (Finset.mem_sdiff.mp (ho hj)).2 (Finset.mem_toList.mp hi)
      rw [Function.update_of_ne hji]
  | U, .inspect i hi cont, obs => by
      simp only [evalCapped]
      rw [sampleList_erase_eq inst hi]
      congr 1
      apply List.map_congr_left
      intro pv _
      congr 1
      rw [evalCapped_eq_sampleList inst σ (cont pv.2) (Function.update obs i pv.2)]
      apply sampleList_congr_eq_on
      intro ω hω
      have hni : i ∉ (U.erase i).toList := by simp
      have hωi : ω i = pv.2 := by simpa using hω i hni
      simp only [runPolicy, hωi]

theorem count_filter_eq_card_finset (σ : ℝ) (R : List ℝ) :
    (R.filter fun x => decide (σ < x)).length =
      (Finset.univ.filter fun j : Fin R.length => σ < R[j]).card := by
  induction R with
  | nil => simp
  | cons a t ih =>
      have hcard_succ : (Finset.univ.filter fun j : Fin (a :: t).length => σ < (a :: t)[j]).card =
          (if σ < a then 1 else 0) + (Finset.univ.filter fun j : Fin t.length => σ < t[j]).card := by
        have hsum1 : (Finset.univ.filter fun j : Fin (a :: t).length => σ < (a :: t)[j]).card =
            ∑ j : Fin (a :: t).length, if σ < (a :: t)[j] then 1 else 0 := by
          rw [Finset.card_filter]
        have hsum2 : (Finset.univ.filter fun j : Fin t.length => σ < t[j]).card =
            ∑ j : Fin t.length, if σ < t[j] then 1 else 0 := by
          rw [Finset.card_filter]
        rw [hsum1, hsum2]
        have hsucc := Fin.sum_univ_succ
          (fun j : Fin (t.length + 1) => if σ < (a :: t)[j] then (1 : ℕ) else 0)
        convert hsucc using 2
        · rfl
        · rfl
      rw [hcard_succ, ← ih]
      by_cases ha : σ < a
      · simp [ha, Nat.add_comm]
      · simp [ha]

/-- Top-`k` identity for Weitzman induction: when `< k` entries of `R` exceed `σ ≥ 0`,
`topKSum k (v :: R) - max (v - σ) 0 = topKSum k (clippedCap σ v :: R)`. -/
theorem topKSum_weitzman_step (k : ℕ) (σ v : ℝ) (hσ : 0 ≤ σ) (hv : 0 ≤ v)
    (R : List ℝ) (hcnt : (R.filter (fun x => decide (σ < x))).length < k) :
    topKSum k (v :: R) - max (v - σ) 0 = topKSum k (Box.clippedCap σ v :: R) := by
  by_cases hvσ : v ≤ σ
  · have hcc : Box.clippedCap σ v = v := by
      unfold Box.clippedCap
      rw [min_eq_left hvσ, max_eq_right hv]
    have hmax : max (v - σ) 0 = 0 := max_eq_right (sub_nonpos.mpr hvσ)
    rw [hcc, hmax, sub_zero]
  · have hσv : σ < v := lt_of_not_ge hvσ
    have hcc : Box.clippedCap σ v = σ := by
      unfold Box.clippedCap
      rw [min_eq_right (le_of_lt hσv), max_eq_right hσ]
    have hmax : max (v - σ) 0 = v - σ := max_eq_left (sub_nonneg.mpr (le_of_lt hσv))
    rw [hcc, hmax]
    let fVS : Fin (v :: R).length → Fin (σ :: R).length := fun i => ⟨i.1, i.2⟩
    let fSV : Fin (σ :: R).length → Fin (v :: R).length := fun i => ⟨i.1, i.2⟩
    have hfVS_inj : Function.Injective fVS := fun a b h => Fin.ext (congrArg Fin.val h)
    have hfSV_inj : Function.Injective fSV := fun a b h => Fin.ext (congrArg Fin.val h)
    apply le_antisymm
    · obtain ⟨T, hTk, hTeq⟩ := topKSum_attained k (v :: R)
      rw [sub_le_iff_le_add, hTeq]
      by_cases h0 : (0 : Fin (v :: R).length) ∈ T
      · have hsum_diff : ∑ i ∈ T, (v :: R)[i] =
            (∑ i ∈ T, (σ :: R)[fVS i]) + (v - σ) := by
          rw [← Finset.add_sum_erase T _ h0, ← Finset.add_sum_erase T _ h0]
          have h0v : (v :: R)[(0 : Fin (v :: R).length)] = v := rfl
          have h0s : (σ :: R)[fVS (0 : Fin (v :: R).length)] = σ := rfl
          rw [h0v, h0s]
          have her : ∑ x ∈ T.erase 0, (v :: R)[x] = ∑ x ∈ T.erase 0, (σ :: R)[fVS x] := by
            apply Finset.sum_congr rfl
            intro x hx
            have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
            obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
            rfl
          linarith
        rw [hsum_diff]
        have hT' : (T.image fVS).card ≤ k := (Finset.card_image_le).trans hTk
        have hsum_img : ∑ i ∈ T, (σ :: R)[fVS i] = ∑ i ∈ T.image fVS, (σ :: R)[i] :=
          (Finset.sum_image (fun a _ b _ hab => hfVS_inj hab)).symm
        rw [hsum_img]
        linarith [topKSum_ge_subset k (σ :: R) hT']
      · have hsum_eq : ∑ i ∈ T, (v :: R)[i] = ∑ i ∈ T.image fVS, (σ :: R)[i] := by
          rw [Finset.sum_image (fun a _ b _ hab => hfVS_inj hab)]
          apply Finset.sum_congr rfl
          intro x hx
          have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
          rfl
        have hT' : (T.image fVS).card ≤ k := (Finset.card_image_le).trans hTk
        have hle := topKSum_ge_subset k (σ :: R) hT'
        linarith
    · obtain ⟨T, hTk, hTeq⟩ := topKSum_attained k (σ :: R)
      have h0_opt : ∃ T0 : Finset (Fin (σ :: R).length),
          T0.card ≤ k ∧ (0 : Fin (σ :: R).length) ∈ T0 ∧
            topKSum k (σ :: R) ≤ ∑ i ∈ T0, (σ :: R)[i] := by
        by_cases h0 : (0 : Fin (σ :: R).length) ∈ T
        · exact ⟨T, hTk, h0, le_of_eq hTeq⟩
        · by_cases hlt : T.card < k
          · refine ⟨insert 0 T, by rw [Finset.card_insert_of_notMem h0]; omega,
              Finset.mem_insert_self _ _, ?_⟩
            rw [hTeq, Finset.sum_insert h0]
            have h0s : (σ :: R)[(0 : Fin (σ :: R).length)] = σ := rfl
            rw [h0s]; linarith
          · have hTeq_k : T.card = k := le_antisymm hTk (le_of_not_gt hlt)
            have hex : ∃ x ∈ T, (σ :: R)[x] ≤ σ := by
              by_contra hno
              push Not at hno
              have hcard_big : (Finset.univ.filter fun j : Fin R.length => σ < R[j]).card < k := by
                rw [← count_filter_eq_card_finset]; exact hcnt
              let S := T.attach.image fun ⟨x, hx⟩ => x.pred (fun h => h0 (h ▸ hx))
              have hS_sub : S ⊆ Finset.univ.filter fun j : Fin R.length => σ < R[j] := by
                intro j hj
                rcases Finset.mem_image.mp hj with ⟨⟨x, hx⟩, _, rfl⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
                obtain ⟨j0, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
                exact hno (Fin.succ j0) hx
              have hS_card : S.card = T.card := by
                have hinj : ∀ a ∈ T.attach, ∀ b ∈ T.attach,
                    (a.1.pred (fun h => h0 (h ▸ a.2)) = b.1.pred (fun h => h0 (h ▸ b.2))) → a = b := by
                  intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
                  ext
                  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
                  have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
                  have := congrArg Fin.succ hab
                  rw [Fin.succ_pred, Fin.succ_pred] at this
                  exact congrArg Fin.val this
                rw [Finset.card_image_of_injOn (fun a ha b hb => hinj a ha b hb), Finset.card_attach]
              have hle_big := Finset.card_le_card hS_sub
              omega
            obtain ⟨x0, hx0T, hx0le⟩ := hex
            refine ⟨insert 0 (T.erase x0), ?_, Finset.mem_insert_self _ _, ?_⟩
            · have hle1 : (T.erase x0).card = k - 1 := by
                rw [Finset.card_erase_of_mem hx0T, hTeq_k]
              by_cases h0e : (0 : Fin (σ :: R).length) ∈ T.erase x0
              · rw [Finset.insert_eq_of_mem h0e]; omega
              · rw [Finset.card_insert_of_notMem h0e]; omega
            · have h0ne : (0 : Fin (σ :: R).length) ∉ T.erase x0 := fun h =>
                h0 (Finset.mem_of_mem_erase h)
              rw [hTeq, Finset.sum_insert h0ne, ← Finset.add_sum_erase T _ hx0T]
              have h0s : (σ :: R)[(0 : Fin (σ :: R).length)] = σ := rfl
              rw [h0s]; linarith
      obtain ⟨T0, hT0k, h0T0, hT0ge⟩ := h0_opt
      rw [le_sub_iff_add_le]
      have hT0' : (T0.image fSV).card ≤ k := (Finset.card_image_le).trans hT0k
      have hle := topKSum_ge_subset k (v :: R) hT0'
      have hsum_diff : ∑ i ∈ T0.image fSV, (v :: R)[i] =
          (∑ i ∈ T0, (σ :: R)[i]) + (v - σ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hfSV_inj hab)]
        rw [← Finset.add_sum_erase T0 _ h0T0, ← Finset.add_sum_erase T0 _ h0T0]
        have h0v : (v :: R)[fSV (0 : Fin (σ :: R).length)] = v := rfl
        have h0s : (σ :: R)[(0 : Fin (σ :: R).length)] = σ := rfl
        rw [h0v, h0s]
        have her : ∑ x ∈ T0.erase 0, (v :: R)[fSV x] = ∑ x ∈ T0.erase 0, (σ :: R)[x] := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
          rfl
        linarith
      linarith

def inlApp (O C : List ℝ) (i : Fin O.length) : Fin (O ++ C).length :=
  ⟨i.1, by rw [List.length_append]; omega⟩

def inrApp (O C : List ℝ) (j : Fin C.length) : Fin (O ++ C).length :=
  ⟨O.length + j.1, by rw [List.length_append]; omega⟩

theorem inlApp_inj (O C : List ℝ) : Function.Injective (inlApp O C) :=
  fun _ _ h => Fin.ext (by simpa [inlApp] using congrArg Fin.val h)

theorem inrApp_inj (O C : List ℝ) : Function.Injective (inrApp O C) :=
  fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [inrApp] at this; omega)

theorem topKSum_append_le_of_nonpos {k : ℕ} (O C : List ℝ) (hC : ∀ x ∈ C, x ≤ 0) :
    topKSum k (O ++ C) ≤ topKSum k O := by
  obtain ⟨T, hTk, hTeq⟩ := topKSum_attained k (O ++ C)
  rw [hTeq]
  let TO : Finset (Fin O.length) := Finset.univ.filter (fun i => inlApp O C i ∈ T)
  have hTO_card : TO.card ≤ k := by
    have hsub : TO.image (inlApp O C) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    calc TO.card = (TO.image (inlApp O C)).card := (Finset.card_image_of_injective _ (inlApp_inj O C)).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ ≤ k := hTk
  have hsum_le : ∑ i ∈ T, (O ++ C)[i] ≤ ∑ i ∈ TO, O[i] := by
    have hsplit : ∑ i ∈ T, (O ++ C)[i] =
        (∑ i ∈ T.filter (fun x : Fin (O ++ C).length => x.1 < O.length), (O ++ C)[i]) +
        (∑ i ∈ T.filter (fun x : Fin (O ++ C).length => ¬ x.1 < O.length), (O ++ C)[i]) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)]
    have hC_nonpos : ∑ i ∈ T.filter (fun x : Fin (O ++ C).length => ¬ x.1 < O.length), (O ++ C)[i] ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have hge : O.length ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
      have hlen : i.1 < O.length + C.length := by rw [← List.length_append]; exact i.2
      have hmem : (O ++ C)[i] ∈ C := by
        have h1 : (O ++ C)[i.1] = C[i.1 - O.length]'(by omega) :=
          List.getElem_append_right hge
        change (O ++ C)[i.1] ∈ C
        rw [h1]
        exact List.getElem_mem _
      exact hC _ hmem
    have hO_eq : ∑ i ∈ T.filter (fun x : Fin (O ++ C).length => x.1 < O.length), (O ++ C)[i] =
        ∑ i ∈ TO, O[i] := by
      apply Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      · intro i hi
        simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and]
        convert (Finset.mem_filter.mp hi).1
        ext; rfl
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨inlApp O C j, ?_, Fin.ext rfl⟩
        simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨hj, j.2⟩
      · intro i hi
        exact List.getElem_append_left (Finset.mem_filter.mp hi).2
    linarith
  exact hsum_le.trans (topKSum_ge_subset k O hTO_card)

theorem topKSum_append_le_of_many_gt {k : ℕ} (σ : ℝ) (O C : List ℝ)
    (hO : k ≤ (O.filter fun x => decide (σ < x)).length)
    (hC : ∀ x ∈ C, x ≤ σ) :
    topKSum k (O ++ C) ≤ topKSum k O := by
  obtain ⟨T, hTk, hTeq⟩ := topKSum_attained k (O ++ C)
  rw [hTeq]
  let TO : Finset (Fin O.length) := Finset.univ.filter (fun i => inlApp O C i ∈ T)
  let TC : Finset (Fin (O ++ C).length) := T.filter (fun x => ¬ x.1 < O.length)
  let BO : Finset (Fin O.length) := Finset.univ.filter (fun i => σ < O[i])
  have hBO_ge : k ≤ BO.card := by
    rw [← count_filter_eq_card_finset]; exact hO
  have hTO_card : TO.card = (T.filter (fun x => x.1 < O.length)).card := by
    apply Finset.card_bij (fun i _ => inlApp O C i)
    · intro i hi
      simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.2⟩
    · intro a _ b _ h; exact inlApp_inj O C h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
      refine ⟨⟨x.1, hxlt⟩, ?_, Fin.ext rfl⟩
      simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hxT; ext; rfl
  have hT_split : T.card = TO.card + TC.card := by
    rw [hTO_card]
    exact (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun x : Fin (O ++ C).length => x.1 < O.length)).symm
  have hrem : TC.card ≤ (BO \ TO).card := by
    have hadd := Finset.card_sdiff_add_card_inter BO TO
    have hinter : (BO ∩ TO).card ≤ TO.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem
  have hS_disj : Disjoint TO S := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp (hSsub hx2)).2 hx1
  have hTS_card : (TO ∪ S).card ≤ k := by
    rw [Finset.card_union_of_disjoint hS_disj, hScard]; omega
  have hTC_le : ∑ i ∈ TC, (O ++ C)[i] ≤ (TC.card : ℝ) * σ := by
    calc ∑ i ∈ TC, (O ++ C)[i] ≤ ∑ _i ∈ TC, σ := by
          apply Finset.sum_le_sum
          intro i hi
          have hge : O.length ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
          have hlen : i.1 < O.length + C.length := by rw [← List.length_append]; exact i.2
          have hmem : (O ++ C)[i] ∈ C := by
            have h1 : (O ++ C)[i.1] = C[i.1 - O.length]'(by omega) :=
              List.getElem_append_right hge
            change (O ++ C)[i.1] ∈ C
            rw [h1]; exact List.getElem_mem _
          exact hC _ hmem
      _ = (TC.card : ℝ) * σ := by simp
  have hS_ge : (S.card : ℝ) * σ ≤ ∑ i ∈ S, O[i] := by
    calc (S.card : ℝ) * σ = ∑ _i ∈ S, σ := by simp
      _ ≤ ∑ i ∈ S, O[i] := by
          apply Finset.sum_le_sum
          intro i hi
          exact le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hSsub hi)).1).2
  have hO_eq : ∑ i ∈ T.filter (fun x : Fin (O ++ C).length => x.1 < O.length), (O ++ C)[i] =
      ∑ i ∈ TO, O[i] := by
    apply Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    · intro i hi
      simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and]
      convert (Finset.mem_filter.mp hi).1; ext; rfl
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      refine ⟨inlApp O C j, ?_, Fin.ext rfl⟩
      simp only [TO, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hj, j.2⟩
    · intro i hi; exact List.getElem_append_left (Finset.mem_filter.mp hi).2
  have hsplit_sum : ∑ i ∈ T, (O ++ C)[i] =
      (∑ i ∈ T.filter (fun x : Fin (O ++ C).length => x.1 < O.length), (O ++ C)[i]) +
      (∑ i ∈ TC, (O ++ C)[i]) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)]
  have htotal : ∑ i ∈ T, (O ++ C)[i] ≤ ∑ i ∈ TO ∪ S, O[i] := by
    rw [hsplit_sum, hO_eq, Finset.sum_union hS_disj]
    rw [hScard] at hS_ge
    linarith
  exact htotal.trans (topKSum_ge_subset k O hTS_card)

/-- Any list permutation induces an index bijection preserving elements. -/
theorem perm_equiv {α : Type*} {L₁ L₂ : List α} (hperm : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₁[i] = L₂[e i] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
      obtain ⟨e, he⟩ := ih
      let f : Fin (x :: l₁).length → Fin (x :: l₂).length
        | ⟨0, _⟩ => ⟨0, by simp⟩
        | ⟨k + 1, hk⟩ => ⟨(e ⟨k, by simpa using hk⟩).1 + 1, by simp⟩
      let g : Fin (x :: l₂).length → Fin (x :: l₁).length
        | ⟨0, _⟩ => ⟨0, by simp⟩
        | ⟨k + 1, hk⟩ => ⟨(e.symm ⟨k, by simpa using hk⟩).1 + 1, by simp⟩
      refine ⟨
        { toFun := f
          invFun := g
          left_inv := fun i => by
            rcases i with ⟨_ | k, hk⟩
            · rfl
            · ext; dsimp [f, g]; simp
          right_inv := fun i => by
            rcases i with ⟨_ | k, hk⟩
            · rfl
            · ext; dsimp [f, g]; simp },
        fun i => by
          rcases i with ⟨_ | k, hk⟩
          · rfl
          · exact he ⟨k, by simpa using hk⟩⟩
  | @swap x y l =>
      let f : Fin (y :: x :: l).length → Fin (x :: y :: l).length := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨1, by simp⟩
        | ⟨1, _⟩ => ⟨0, by simp⟩
        | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
      let g : Fin (x :: y :: l).length → Fin (y :: x :: l).length := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨1, by simp⟩
        | ⟨1, _⟩ => ⟨0, by simp⟩
        | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
      refine ⟨
        { toFun := f
          invFun := g
          left_inv := fun i => by
            rcases i with ⟨m, hm⟩
            match m with
            | 0 => rfl
            | 1 => rfl
            | k + 2 => rfl
          right_inv := fun i => by
            rcases i with ⟨m, hm⟩
            match m with
            | 0 => rfl
            | 1 => rfl
            | k + 2 => rfl },
        fun i => by
          rcases i with ⟨m, hm⟩
          match m with
          | 0 => rfl
          | 1 => rfl
          | k + 2 => rfl⟩
  | @trans _ _ _ _ _ ih1 ih2 =>
      obtain ⟨e1, he1⟩ := ih1
      obtain ⟨e2, he2⟩ := ih2
      exact ⟨e1.trans e2, fun i => (he1 i).trans (he2 (e1 i))⟩

theorem topKSum_perm {k : ℕ} {L₁ L₂ : List ℝ} (hperm : L₁.Perm L₂) :
    topKSum k L₁ = topKSum k L₂ := by
  have hle : ∀ {A B : List ℝ}, A.Perm B → topKSum k A ≤ topKSum k B := by
    intro A B hp
    obtain ⟨e, he⟩ := perm_equiv hp
    obtain ⟨T, hTk, hTeq⟩ := topKSum_attained k A
    rw [hTeq]
    have hsum : ∑ i ∈ T, A[i] = ∑ j ∈ T.image e, B[j] := by
      rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      exact Finset.sum_congr rfl fun i _ => he i
    rw [hsum]
    exact topKSum_ge_subset k B ((Finset.card_image_le).trans hTk)
  exact le_antisymm (hle hperm) (hle hperm.symm)

theorem topKSum_split_union {n : ℕ} (inst : Instance n)
    (U R : Finset (Fin n)) (hR : R.card ≤ inst.h) (obs : Fin n → ℝ) :
    ∃ S_open S_closed : Finset (Fin n),
      S_open ⊆ Finset.univ \ (U ∪ R) ∧ S_closed ⊆ R ∧
      S_closed.card ≤ inst.h ∧ S_open.card + S_closed.card ≤ inst.k ∧
      topKSum inst.k
        ((Finset.univ \ (U ∪ R)).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean) =
        ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean := by
  let L1 := (Finset.univ \ (U ∪ R)).toList
  let L2 := R.toList
  let O := L1.map obs
  let C := L2.map fun j => (inst.boxes j).mean
  obtain ⟨T, hTk, hTeq⟩ := topKSum_attained inst.k (O ++ C)
  let S_open : Finset (Fin n) :=
    (Finset.univ.filter fun i : Fin O.length => inlApp O C i ∈ T).image
      (fun i => L1[i.1]'(by simpa [O] using i.2))
  let S_closed : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin C.length => inrApp O C j ∈ T).image
      (fun j => L2[j.1]'(by simpa [C] using j.2))
  have ho : S_open ⊆ Finset.univ \ (U ∪ R) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hc_sub_R : S_closed ⊆ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hch : S_closed.card ≤ inst.h := (Finset.card_le_card hc_sub_R).trans hR
  have ht : S_open.card + S_closed.card ≤ inst.k := by
    let TO := T.filter (fun x : Fin (O ++ C).length => x.1 < O.length)
    let TC := T.filter (fun x : Fin (O ++ C).length => ¬ x.1 < O.length)
    have hO_le : S_open.card ≤ TO.card := by
      calc S_open.card ≤ (Finset.univ.filter fun i : Fin O.length => inlApp O C i ∈ T).card :=
            Finset.card_image_le
        _ = TO.card := by
            apply Finset.card_bij (fun i _ => inlApp O C i)
            · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
            · intro a _ b _ h; exact inlApp_inj O C h
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
              refine ⟨⟨x.1, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
              convert hxT; ext; rfl
    have hC_le : S_closed.card ≤ TC.card := by
      calc S_closed.card ≤ (Finset.univ.filter fun j : Fin C.length => inrApp O C j ∈ T).card :=
            Finset.card_image_le
        _ = TC.card := by
            apply Finset.card_bij (fun j _ => inrApp O C j)
            · intro j hj
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩
              dsimp [inrApp]; omega
            · intro a _ b _ h; exact inrApp_inj O C h
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxT, _⟩
              have hxlen : x.1 < O.length + C.length := by simpa [List.length_append] using x.2
              refine ⟨⟨x.1 - O.length, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · convert hxT; ext; dsimp [inrApp]; omega
              · ext; dsimp [inrApp]; omega
    have hsum_card : TO.card + TC.card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)
    omega
  have hnodup1 : L1.Nodup := Finset.nodup_toList _
  have hnodup2 : L2.Nodup := Finset.nodup_toList _
  have hinj1 : Function.Injective (fun i : Fin O.length => L1[i.1]'(by simpa [O] using i.2)) := by
    intro a b hab
    exact Fin.ext (hnodup1.getElem_inj_iff.mp hab)
  have hinj2 : Function.Injective (fun j : Fin C.length => L2[j.1]'(by simpa [C] using j.2)) := by
    intro a b hab
    exact Fin.ext (hnodup2.getElem_inj_iff.mp hab)
  have hsum_eq : ∑ i ∈ T, (O ++ C)[i] = ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ hab => hinj1 hab)]
      apply Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        convert (Finset.mem_filter.mp hx).1
        ext; rfl
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨inlApp O C i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩, Fin.ext rfl⟩
      · intro x hx
        have hxlt := (Finset.mem_filter.mp hx).2
        have h1 : (O ++ C)[x.1] = O[x.1]'hxlt := List.getElem_append_left hxlt
        change (O ++ C)[x.1] = obs (L1[x.1]'(by simpa [O] using hxlt))
        rw [h1]; simp [O]
    · rw [Finset.sum_image (fun a _ b _ hab => hinj2 hab)]
      apply Finset.sum_bij (fun x hx =>
        ⟨x.1 - O.length, by
          have hxlen : x.1 < O.length + C.length := by rw [← List.length_append]; exact x.2
          have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
          omega⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        convert (Finset.mem_filter.mp hx).1
        ext; dsimp [inrApp]; omega
      · intro a ha b hb h
        have ha_ge := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
        have hb_ge := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
        have hv : a.1 - O.length = b.1 - O.length := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hlen : O.length + j.1 < (O ++ C).length := by rw [List.length_append]; omega
        refine ⟨⟨O.length + j.1, hlen⟩,
          Finset.mem_filter.mpr ⟨by simpa [inrApp] using (Finset.mem_filter.mp hj).2, by dsimp; omega⟩,
          Fin.ext (by simp)⟩
      · intro x hx
        have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        have hlen : x.1 < O.length + C.length := by rw [← List.length_append]; exact x.2
        have h1 : (O ++ C)[x.1] = C[x.1 - O.length]'(by omega) := List.getElem_append_right hge
        have hlen2 : x.1 - O.length < L2.length := by
          have : x.1 - O.length < C.length := by omega
          simpa [C] using this
        change (O ++ C)[x.1] = (inst.boxes (L2[x.1 - O.length]'hlen2)).mean
        rw [h1]; simp [C]
  exact ⟨S_open, S_closed, ho, hc_sub_R, hch, ht, hTeq.trans hsum_eq⟩

def weitzmanStopPol {n : ℕ} (inst : Instance n) (R : Finset (Fin n)) (hR : R.card ≤ inst.h)
    (U_full : Finset (Fin n)) (hR_sub : R ⊆ U_full) (obs : Fin n → ℝ) :
    Policy n inst.k inst.h U_full :=
  let h := topKSum_split_union inst (U_full \ R) R hR obs
  let So := h.choose
  let Sc := h.choose_spec.choose
  let spec := h.choose_spec.choose_spec
  .stop So Sc (by rw [← Finset.sdiff_union_of_subset hR_sub]; exact spec.1)
    (spec.2.1.trans hR_sub) spec.2.2.1 spec.2.2.2.1

theorem evalPolicy_weitzmanStopPol {n : ℕ} (inst : Instance n) (R : Finset (Fin n))
    (hR : R.card ≤ inst.h) (U_full : Finset (Fin n)) (hR_sub : R ⊆ U_full) (obs : Fin n → ℝ) :
    evalPolicy inst (weitzmanStopPol inst R hR U_full hR_sub obs) obs =
      topKSum inst.k ((Finset.univ \ U_full).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean) := by
  simp only [weitzmanStopPol, evalPolicy]
  have heq := (topKSum_split_union inst (U_full \ R) R hR obs).choose_spec.choose_spec.2.2.2.2
  rw [← heq, Finset.sdiff_union_of_subset hR_sub]

/-- Explicit Weitzman policy on `U_full` (with `R ⊆ U_full`) that reserves `R` closed-only and inspects `U_full \ R` in order `ord`. -/
def weitzmanPolicy {n : ℕ} (inst : Instance n) (R : Finset (Fin n)) (hR : R.card ≤ inst.h)
    (σ : Fin n → ℝ) (ord : List (Fin n))
    (U_full : Finset (Fin n)) (hR_sub : R ⊆ U_full) (obs : Fin n → ℝ) :
    Policy n inst.k inst.h U_full :=
  let stopPol := weitzmanStopPol inst R hR U_full hR_sub obs
  match firstLive ord (U_full \ R) with
  | none => stopPol
  | some i =>
      if hi : i ∈ U_full \ R then
        let O := (Finset.univ \ U_full).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean
        if 0 < σ i ∧ (O.filter fun x => decide (σ i < x)).length < inst.k then
          have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ R := (Finset.mem_sdiff.mp hi).2
          have hR_sub' : R ⊆ U_full.erase i := Finset.subset_erase.mpr ⟨hR_sub, hi_not_R⟩
          .inspect i hi_full fun v =>
            weitzmanPolicy inst R hR σ ord (U_full.erase i) hR_sub' (Function.update obs i v)
        else stopPol
      else stopPol
termination_by U_full.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi_full

theorem firstLive_sdiff_eq {n : ℕ} (ord : List (Fin n)) (U_full R : Finset (Fin n))
    (hord : ∀ j ∈ R, j ∉ ord) :
    firstLive ord (U_full \ R) = firstLive ord U_full := by
  unfold firstLive
  induction ord with
  | nil => rfl
  | cons a t ih =>
      have ha_not_R : a ∉ R := fun haR => hord a haR (by simp)
      have ha_iff : (a ∈ U_full \ R) ↔ (a ∈ U_full) := by simp [ha_not_R]
      simp only [List.find?_cons]
      by_cases ha : a ∈ U_full
      · have ha' : a ∈ U_full \ R := ha_iff.mpr ha
        simp [ha, ha']
      · have ha' : a ∉ U_full \ R := fun h => ha (ha_iff.mp h)
        simp only [ha, ha', decide_false]
        exact ih (fun j hj hjt => hord j hj (List.mem_cons_of_mem _ hjt))

theorem weitzmanPolicy_isFixedReserve {n : ℕ} (inst : Instance n) (R : Finset (Fin n))
    (hR : R.card ≤ inst.h) (σ : Fin n → ℝ) (ord : List (Fin n))
    (hord : ∀ j ∈ R, j ∉ ord)
    (U_full : Finset (Fin n)) (hR_sub : R ⊆ U_full) (obs : Fin n → ℝ) :
    IsFixedReserve R ord (weitzmanPolicy inst R hR σ ord U_full hR_sub obs) := by
  induction hcard : U_full.card using Nat.strong_induction_on generalizing U_full obs with
  | ind m ih =>
    unfold weitzmanPolicy
    have hSc_comm : (topKSum_split_union inst (U_full \ R) R hR obs).choose_spec.choose ⊆
        Finset.univ \ (Finset.univ \ R) := by
      intro x hx
      have hxR : x ∈ R := (topKSum_split_union inst (U_full \ R) R hR obs).choose_spec.choose_spec.2.1 hx
      simp [hxR]
    cases hfl : firstLive ord (U_full \ R) with
    | none =>
        exact ⟨hSc_comm, trivial⟩
    | some i =>
        dsimp only
        have hi : i ∈ U_full \ R := firstLive_mem hfl
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        split_ifs with hcond
        · have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ R := (Finset.mem_sdiff.mp hi).2
          have hR_sub' : R ⊆ U_full.erase i := Finset.subset_erase.mpr ⟨hR_sub, hi_not_R⟩
          have hlt : (U_full.erase i).card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hi_full
          have hcont := fun v => ih (U_full.erase i).card hlt (U_full.erase i) hR_sub' (Function.update obs i v) rfl
          have hfl_full : firstLive ord U_full = some i := by
            rw [← firstLive_sdiff_eq ord U_full R hord]; exact hfl
          exact ⟨⟨by simp [hi_not_R], fun v => (hcont v).1⟩, ⟨hfl_full, fun v => (hcont v).2⟩⟩
        · exact ⟨hSc_comm, trivial⟩

theorem firstLive_max_resVal {n : ℕ} (σ : Fin n → ℝ) (ord : List (Fin n))
    (hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord)
    (U : Finset (Fin n)) (hord_mem : ∀ j ∈ U, j ∈ ord)
    {i : Fin n} (hfl : firstLive ord U = some i) :
    ∀ j ∈ U, σ j ≤ σ i := by
  induction ord with
  | nil => simp [firstLive] at hfl
  | cons a t ih_ord =>
      intro j hj
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · have hj_ord : j ∈ a :: t := hord_mem j hj
        simp only [firstLive, List.find?_cons] at hfl
        by_cases ha : a ∈ U
        · simp only [ha, decide_true, Option.some.injEq] at hfl
          subst hfl
          have hj_t : j ∈ t := by
            rcases List.mem_cons.mp hj_ord with rfl | ht
            · exact False.elim (hji rfl)
            · exact ht
          exact (List.pairwise_cons.mp hord_pw).1 j hj_t
        · simp only [ha, decide_false] at hfl
          have hmem_t : ∀ x ∈ U, x ∈ t := by
            intro x hx
            rcases List.mem_cons.mp (hord_mem x hx) with rfl | ht
            · exact False.elim (ha hx)
            · exact ht
          exact ih_ord (List.pairwise_cons.mp hord_pw).2 hmem_t hfl j hj

theorem weitzmanPolicy_ge_sampleList {n : ℕ} (inst : Instance n) (R : Finset (Fin n))
    (hR : R.card ≤ inst.h) (σ : Fin n → ℝ) (hres : ∀ i, (inst.boxes i).HasResVal (σ i))
    (ord : List (Fin n))
    (hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord)
    (hord_mem : ∀ i, i ∉ R → i ∈ ord)
    (U_full : Finset (Fin n)) (hR_sub : R ⊆ U_full) (obs : Fin n → ℝ) :
    sampleList inst (U_full \ R).toList (fun ω =>
      topKSum inst.k
        (((Finset.univ \ U_full).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean) ++
          ((U_full \ R).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs ≤
      evalPolicy inst (weitzmanPolicy inst R hR σ ord U_full hR_sub obs) obs := by
  induction hcard : U_full.card using Nat.strong_induction_on generalizing U_full obs with
  | ind m ih =>
    let O := (Finset.univ \ U_full).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean
    have hstop_eq : evalPolicy inst (weitzmanStopPol inst R hR U_full hR_sub obs) obs = topKSum inst.k O :=
      evalPolicy_weitzmanStopPol inst R hR U_full hR_sub obs
    have hstop_case : (∀ ω : Fin n → ℝ,
        topKSum inst.k (O ++ ((U_full \ R).toList.map fun i => Box.clippedCap (σ i) (ω i))) ≤
          topKSum inst.k O) →
        sampleList inst (U_full \ R).toList (fun ω =>
          topKSum inst.k (O ++ ((U_full \ R).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs ≤
          topKSum inst.k O := by
      intro hpt
      calc sampleList inst (U_full \ R).toList (fun ω =>
            topKSum inst.k (O ++ ((U_full \ R).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs
          ≤ sampleList inst (U_full \ R).toList (fun _ => topKSum inst.k O) obs :=
            sampleList_mono inst (U_full \ R).toList hpt obs
        _ = topKSum inst.k O := sampleList_const inst (U_full \ R).toList _ obs
    have hfirst_none : firstLive ord (U_full \ R) = none → U_full \ R = ∅ := by
      intro hnone
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
      have hx_ord : x ∈ ord := hord_mem x hxR
      have hnone' := List.find?_eq_none.mp hnone x hx_ord
      simp [hx] at hnone'
    have hfirst_max : ∀ i, firstLive ord (U_full \ R) = some i → ∀ j ∈ U_full \ R, σ j ≤ σ i :=
      fun _ hfl j hj => firstLive_max_resVal σ ord hord_pw (U_full \ R)
        (fun x hx => hord_mem x (Finset.mem_sdiff.mp hx).2) hfl j hj
    unfold weitzmanPolicy
    cases hfl : firstLive ord (U_full \ R) with
    | none =>
        have hUe : U_full \ R = ∅ := hfirst_none hfl
        have hUlist : (U_full \ R).toList = [] := by simp [hUe]
        rw [hUlist]
        simp only [sampleList, List.map_nil, List.append_nil]
        exact le_of_eq hstop_eq.symm
    | some i =>
        dsimp only
        have hi : i ∈ U_full \ R := firstLive_mem hfl
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        have hmax_i := hfirst_max i hfl
        split_ifs with hcond
        · have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ R := (Finset.mem_sdiff.mp hi).2
          have hR_sub' : R ⊆ U_full.erase i := Finset.subset_erase.mpr ⟨hR_sub, hi_not_R⟩
          have hlt : (U_full.erase i).card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hi_full
          have hU_erase : (U_full.erase i) \ R = (U_full \ R).erase i := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
          have hperm_U : (U_full \ R).toList.Perm (i :: ((U_full \ R).erase i).toList) := by
            rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
              (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)]
            intro x
            simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hi]
            · simp [hxi]
          rw [sampleList_perm inst hperm_U (Finset.nodup_toList _)]
          simp only [sampleList, evalPolicy]
          have hcost : (inst.boxes i).cost =
              ((inst.boxes i).support.map fun pv => pv.1 * max (pv.2 - σ i) 0).sum :=
            (hres i).symm
          have hstep : ∀ pv ∈ (inst.boxes i).support,
              sampleList inst ((U_full \ R).erase i).toList (fun ω =>
                topKSum inst.k (O ++ ((U_full \ R).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (Function.update obs i pv.2) ≤
              evalPolicy inst
                (weitzmanPolicy inst R hR σ ord (U_full.erase i) hR_sub' (Function.update obs i pv.2))
                (Function.update obs i pv.2) - max (pv.2 - σ i) 0 := by
            intro pv hpv
            have hih := ih (U_full.erase i).card hlt (U_full.erase i) hR_sub' (Function.update obs i pv.2) rfl
            rw [hU_erase] at hih
            have hO_perm : ((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2)).Perm
                (pv.2 :: (Finset.univ \ U_full).toList.map obs) := by
              have hset : (Finset.univ \ U_full.erase i).toList.Perm (i :: (Finset.univ \ U_full).toList) := by
                rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
                  (List.nodup_cons.mpr ⟨by simp [hi_full], Finset.nodup_toList _⟩)]
                intro x
                simp only [Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
                  List.mem_cons, true_and, not_and]
                by_cases hxi : x = i
                · subst hxi; simp [hi_full]
                · simp [hxi]
              refine (hset.map _).trans ?_
              simp only [List.map_cons, Function.update_self]
              apply List.Perm.cons
              have hcongr : (Finset.univ \ U_full).toList.map (Function.update obs i pv.2) =
                  (Finset.univ \ U_full).toList.map obs := by
                apply List.map_congr_left
                intro x hx
                have hxi : x ≠ i := fun h => by
                  subst h; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 hi_full
                rw [Function.update_of_ne hxi]
              rw [hcongr]
            have hstep_pt : ∀ ω : Fin n → ℝ,
                (∀ j ∉ ((U_full \ R).erase i).toList, ω j = Function.update obs i pv.2 j) →
                topKSum inst.k (O ++ ((U_full \ R).toList.map fun j => Box.clippedCap (σ j) (ω j))) =
                  topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                    max (pv.2 - σ i) 0 := by
              intro ω hω
              have hωi : ω i = pv.2 := by simpa using hω i (by simp)
              let O_obs := (Finset.univ \ U_full).toList.map obs
              let R_means := R.toList.map fun j => (inst.boxes j).mean
              let U_er := ((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j)
              have hperm1 : (O ++ ((U_full \ R).toList.map fun j => Box.clippedCap (σ j) (ω j))).Perm
                  (Box.clippedCap (σ i) pv.2 :: (O_obs ++ R_means ++ U_er)) := by
                have hpU := hperm_U.map (fun j => Box.clippedCap (σ j) (ω j))
                simp only [List.map_cons, hωi] at hpU
                have h1 : (O ++ ((U_full \ R).toList.map fun j => Box.clippedCap (σ j) (ω j))).Perm
                    (O ++ (Box.clippedCap (σ i) pv.2 :: U_er)) := List.Perm.append_left O hpU
                refine h1.trans ?_
                have h2 : O ++ (Box.clippedCap (σ i) pv.2 :: U_er) =
                    (O_obs ++ R_means) ++ (Box.clippedCap (σ i) pv.2 :: U_er) := rfl
                rw [h2]
                simpa [List.append_assoc] using
                  (List.perm_middle : ((O_obs ++ R_means) ++ Box.clippedCap (σ i) pv.2 :: U_er).Perm
                    (Box.clippedCap (σ i) pv.2 :: ((O_obs ++ R_means) ++ U_er)))
              have hperm2 : (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R_means) ++ U_er).Perm
                  (pv.2 :: (O_obs ++ R_means ++ U_er)) := by
                have h1 := List.Perm.append_right (R_means ++ U_er) hO_perm
                simpa [O_obs, R_means, U_er, List.append_assoc] using h1
              rw [topKSum_perm hperm1, topKSum_perm hperm2]
              have hcnt : ((O_obs ++ R_means ++ U_er).filter fun x => decide (σ i < x)).length < inst.k := by
                have hU_zero : (U_er.filter fun x => decide (σ i < x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
                  have hjU : j ∈ U_full \ R := Finset.mem_of_mem_erase (Finset.mem_toList.mp hj)
                  have hle_i : Box.clippedCap (σ j) (ω j) ≤ σ i := by
                    unfold Box.clippedCap
                    exact max_le (le_of_lt hcond.1) ((min_le_right _ _).trans (hmax_i j hjU))
                  simp [not_lt.mpr hle_i]
                have hsplit_f : O_obs ++ R_means ++ U_er = O ++ U_er := rfl
                rw [hsplit_f, List.filter_append, List.length_append, hU_zero, List.length_nil, add_zero]
                exact hcond.2
              exact (topKSum_weitzman_step inst.k (σ i) pv.2 (le_of_lt hcond.1)
                ((inst.boxes i).prize_nonneg pv hpv) _ hcnt).symm
            have hcongr_s := sampleList_congr_eq_on inst ((U_full \ R).erase i).toList _ _
              (Function.update obs i pv.2) hstep_pt
            rw [hcongr_s]
            have hsub_s : sampleList inst ((U_full \ R).erase i).toList (fun ω =>
                topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                  max (pv.2 - σ i) 0) (Function.update obs i pv.2) =
                sampleList inst ((U_full \ R).erase i).toList (fun ω =>
                  topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                  (Function.update obs i pv.2) - max (pv.2 - σ i) 0 := by
              have hadd_f := sampleList_add inst ((U_full \ R).erase i).toList
                (fun ω => topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (fun _ => -max (pv.2 - σ i) 0) (Function.update obs i pv.2)
              have hconst_f := sampleList_const inst ((U_full \ R).erase i).toList (-max (pv.2 - σ i) 0)
                (Function.update obs i pv.2)
              have hsub_fn : (fun ω : Fin n → ℝ => topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                  max (pv.2 - σ i) 0) =
                  (fun ω : Fin n → ℝ => topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full \ R).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) +
                    (-max (pv.2 - σ i) 0)) := by
                ext ω; ring
              rw [hsub_fn, hadd_f, hconst_f]; ring
            rw [hsub_s]
            linarith
          have hsum_le : ((inst.boxes i).support.map fun pv =>
              pv.1 * sampleList inst ((U_full \ R).erase i).toList (fun ω =>
                topKSum inst.k (O ++ ((U_full \ R).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (Function.update obs i pv.2)).sum ≤
              ((inst.boxes i).support.map fun pv =>
                pv.1 * (evalPolicy inst
                  (weitzmanPolicy inst R hR σ ord (U_full.erase i) hR_sub' (Function.update obs i pv.2))
                  (Function.update obs i pv.2) - max (pv.2 - σ i) 0)).sum :=
            list_sum_map_le _ fun pv hpv => mul_le_mul_of_nonneg_left (hstep pv hpv)
              ((inst.boxes i).prob_nonneg pv hpv)
          have hsplit_rhs : ((inst.boxes i).support.map fun pv =>
              pv.1 * (evalPolicy inst
                (weitzmanPolicy inst R hR σ ord (U_full.erase i) hR_sub' (Function.update obs i pv.2))
                (Function.update obs i pv.2) - max (pv.2 - σ i) 0)).sum =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * evalPolicy inst
                  (weitzmanPolicy inst R hR σ ord (U_full.erase i) hR_sub' (Function.update obs i pv.2))
                  (Function.update obs i pv.2)).sum - (inst.boxes i).cost := by
            rw [hcost]
            induction (inst.boxes i).support with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons] at iht ⊢; linarith
          linarith
        · rw [hstop_eq]
          apply hstop_case
          intro ω
          by_cases hσ0 : σ i ≤ 0
          · apply topKSum_append_le_of_nonpos
            intro x hx
            rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hjU : j ∈ U_full \ R := Finset.mem_toList.mp hj
            have hle0 : σ j ≤ 0 := (hmax_i j hjU).trans hσ0
            unfold Box.clippedCap
            exact max_le le_rfl ((min_le_right _ _).trans hle0)
          · have hσ_pos : 0 < σ i := lt_of_not_ge hσ0
            have hO_ge : inst.k ≤ (O.filter fun x => decide (σ i < x)).length := by
              by_contra hlt
              exact hcond ⟨hσ_pos, lt_of_not_ge hlt⟩
            apply topKSum_append_le_of_many_gt (σ i) O _ hO_ge
            intro x hx
            rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hjU : j ∈ U_full \ R := Finset.mem_toList.mp hj
            unfold Box.clippedCap
            exact max_le (le_of_lt hσ_pos) ((min_le_right _ _).trans (hmax_i j hjU))

/-! ## 6. Fixed-Reserve Theorem (1/2 and r/h) & Fixed Nonadaptive Samples (0) -/

theorem sampleList_sum {α : Type*} [DecidableEq α] {n : ℕ} (inst : Instance n)
    (L : List (Fin n)) (S : Finset α) (f : α → (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ) :
    sampleList inst L (fun ω => ∑ x ∈ S, f x ω) obs =
      ∑ x ∈ S, sampleList inst L (f x) obs := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact sampleList_const inst L 0 obs
  | @insert a s ha ih =>
      have hfun : (fun ω => ∑ x ∈ insert a s, f x ω) =
          (fun ω => f a ω + ∑ x ∈ s, f x ω) := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun, sampleList_add, ih, Finset.sum_insert ha]

theorem mul_choose_eq_choose_mul :
    ∀ (h r : ℕ), 1 ≤ r → r ≤ h → r * Nat.choose h r = h * Nat.choose (h - 1) (r - 1)
  | 0, r, hr1, hrh => by omega
  | h + 1, 0, hr1, _ => by omega
  | h + 1, 1, _, _ => by simp
  | h + 1, r' + 2, _, hrh => by
      by_cases hlt : r' + 2 = h + 1
      · rw [hlt, Nat.choose_self]; simp [Nat.choose_self]
      · have hr_le : r' + 2 ≤ h := by omega
        have hh1 : 1 ≤ h := by omega
        have ih1 := mul_choose_eq_choose_mul h (r' + 1) (by omega) (by omega)
        have ih2 := mul_choose_eq_choose_mul h (r' + 2) (by omega) hr_le
        have hch1 : Nat.choose (h + 1) (r' + 2) = Nat.choose h (r' + 1) + Nat.choose h (r' + 2) :=
          Nat.choose_succ_succ h (r' + 1)
        have hch2 : Nat.choose h (r' + 1) =
            Nat.choose (h - 1) r' + Nat.choose (h - 1) (r' + 1) := by
          obtain ⟨h0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          exact Nat.choose_succ_succ h0 r'
        rw [hch1]
        have hmul : (r' + 2) * (Nat.choose h (r' + 1) + Nat.choose h (r' + 2)) =
            (r' + 1) * Nat.choose h (r' + 1) + Nat.choose h (r' + 1) +
              (r' + 2) * Nat.choose h (r' + 2) := by ring
        rw [hmul, ih1, ih2]
        simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
        calc h * Nat.choose (h - 1) r' + Nat.choose h (r' + 1) + h * Nat.choose (h - 1) (r' + 1)
            = h * (Nat.choose (h - 1) r' + Nat.choose (h - 1) (r' + 1)) + Nat.choose h (r' + 1) := by ring
          _ = h * Nat.choose h (r' + 1) + Nat.choose h (r' + 1) := by rw [← hch2]
          _ = (h + 1) * Nat.choose h (r' + 1) := by ring

theorem choose_symm_le (h r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ h) :
    Nat.choose (h - 1) (r - 1) ≤ Nat.choose (h - 1) r := by
  have h1 := mul_choose_eq_choose_mul h r hr1 (by omega)
  have h2 : Nat.choose h r = Nat.choose (h - 1) (r - 1) + Nat.choose (h - 1) r := by
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact Nat.choose_succ_succ h' r'
  rw [h2, mul_add] at h1
  have hle : r * Nat.choose (h - 1) (r - 1) ≤ (h - r) * Nat.choose (h - 1) (r - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul_le : r * Nat.choose (h - 1) (r - 1) ≤ r * Nat.choose (h - 1) r := by
    have hsub : (h - r) * Nat.choose (h - 1) (r - 1) =
        h * Nat.choose (h - 1) (r - 1) - r * Nat.choose (h - 1) (r - 1) := Nat.sub_mul _ _ _
    omega
  exact Nat.le_of_mul_le_mul_left hmul_le hr1

theorem card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (B : Finset α) {x : α} (hx : x ∈ B) {r : ℕ} (hr1 : 1 ≤ r) :
    ((B.powersetCard r).filter (fun S => x ∈ S)).card = Nat.choose (B.card - 1) (r - 1) := by
  have hbij : ((B.powersetCard r).filter (fun S => x ∈ S)).card =
      ((B.erase x).powersetCard (r - 1)).card := by
    apply Finset.card_bij (fun S _ => S.erase x)
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hxS⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨hSB, hSc⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hSB,
        by rw [Finset.card_erase_of_mem hxS, hSc]⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hx1 : x ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hx2 : x ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, hEq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTB, hTc⟩
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (hTB h)).1 rfl
      refine ⟨insert x T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx, hTB.trans (Finset.erase_subset _ _)⟩,
         by rw [Finset.card_insert_of_notMem hxT, hTc]; omega⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hxT⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

theorem card_powersetCard_filter_notMem {α : Type*} [DecidableEq α]
    (B : Finset α) {x : α} (hx : x ∈ B) (r : ℕ) :
    ((B.powersetCard r).filter (fun S => x ∉ S)).card = Nat.choose (B.card - 1) r := by
  have heq : (B.powersetCard r).filter (fun S => x ∉ S) = (B.erase x).powersetCard r := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSB, hSc⟩, hxS⟩
      exact ⟨Finset.subset_erase.mpr ⟨hSB, hxS⟩, hSc⟩
    · rintro ⟨hSB, hSc⟩
      exact ⟨⟨hSB.trans (Finset.erase_subset _ _), hSc⟩, fun h => (Finset.mem_erase.mp (hSB h)).1 rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

theorem topKSum_R_union_ge {n : ℕ} (k : ℕ) (R O_set C_set : Finset (Fin n))
    (hO : O_set ⊆ Finset.univ \ R) (hC : C_set ⊆ R) (hcard : O_set.card + C_set.card ≤ k)
    (f g : Fin n → ℝ) :
    ∑ i ∈ O_set, f i + ∑ j ∈ C_set, g j ≤
      topKSum k (R.toList.map g ++ (Finset.univ \ R).toList.map f) := by
  let L1 := R.toList.map g
  let L2 := (Finset.univ \ R).toList.map f
  let T1 : Finset (Fin (L1 ++ L2).length) :=
    C_set.attach.image fun ⟨j, hj⟩ =>
      let idx := R.toList.idxOf j
      have hmem : j ∈ R.toList := Finset.mem_toList.mpr (hC hj)
      have hlt : idx < R.toList.length := List.idxOf_lt_length_iff.mpr hmem
      inlApp L1 L2 ⟨idx, by simpa [L1] using hlt⟩
  let T2 : Finset (Fin (L1 ++ L2).length) :=
    O_set.attach.image fun ⟨i, hi⟩ =>
      let idx := (Finset.univ \ R).toList.idxOf i
      have hmem : i ∈ (Finset.univ \ R).toList := Finset.mem_toList.mpr (hO hi)
      have hlt : idx < (Finset.univ \ R).toList.length := List.idxOf_lt_length_iff.mpr hmem
      inrApp L1 L2 ⟨idx, by simpa [L2] using hlt⟩
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨⟨j, hj⟩, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨⟨i, hi⟩, _, hEq⟩
    have hv := congrArg Fin.val hEq
    dsimp [inlApp, inrApp] at hv
    have hlt1 : R.toList.idxOf j < L1.length := by
      simpa [L1] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hC hj))
    omega
  have hT1_card : T1.card ≤ C_set.card := (Finset.card_image_le).trans (by simp)
  have hT2_card : T2.card ≤ O_set.card := (Finset.card_image_le).trans (by simp)
  have hcard_union : (T1 ∪ T2).card ≤ k := by
    rw [Finset.card_union_of_disjoint hdisj]; omega
  have h1_eq : ∑ x ∈ T1, (L1 ++ L2)[x] = ∑ j ∈ C_set, g j := by
    have hinj1 : ∀ a ∈ C_set.attach, ∀ b ∈ C_set.attach,
        (fun ⟨j, hj⟩ => inlApp L1 L2 ⟨R.toList.idxOf j, by
          simpa [L1] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hC hj))⟩) a =
        (fun ⟨j, hj⟩ => inlApp L1 L2 ⟨R.toList.idxOf j, by
          simpa [L1] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hC hj))⟩) b →
        a = b := by
      intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      have hv := congrArg Fin.val (inlApp_inj L1 L2 hab)
      dsimp at hv
      have ha_mem : a ∈ R.toList := Finset.mem_toList.mpr (hC ha)
      have hb_mem : b ∈ R.toList := Finset.mem_toList.mpr (hC hb)
      have heq_opt := congrArg (fun idx => R.toList[idx]?) hv
      have hfin : a = b := by
        simpa [List.getElem?_idxOf ha_mem, List.getElem?_idxOf hb_mem] using heq_opt
      exact Subtype.ext hfin
    rw [Finset.sum_image (fun a ha b hb => hinj1 a ha b hb)]
    have hcongr : ∑ x ∈ C_set.attach, (L1 ++ L2)[inlApp L1 L2 ⟨R.toList.idxOf x.1, by
        simpa [L1] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hC x.2))⟩] =
        ∑ x ∈ C_set.attach, g x.1 := by
      apply Finset.sum_congr rfl
      intro ⟨j, hj⟩ _
      have hmem : j ∈ R.toList := Finset.mem_toList.mpr (hC hj)
      have hlt : R.toList.idxOf j < L1.length := by
        simpa [L1] using List.idxOf_lt_length_iff.mpr hmem
      have h1 : (L1 ++ L2)[inlApp L1 L2 ⟨R.toList.idxOf j, hlt⟩] =
          L1[R.toList.idxOf j]'hlt := List.getElem_append_left hlt
      rw [h1]
      simp [L1, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)]
    rw [hcongr]
    exact Finset.sum_attach C_set g
  have h2_eq : ∑ x ∈ T2, (L1 ++ L2)[x] = ∑ i ∈ O_set, f i := by
    have hinj2 : ∀ a ∈ O_set.attach, ∀ b ∈ O_set.attach,
        (fun ⟨i, hi⟩ => inrApp L1 L2 ⟨(Finset.univ \ R).toList.idxOf i, by
          simpa [L2] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hO hi))⟩) a =
        (fun ⟨i, hi⟩ => inrApp L1 L2 ⟨(Finset.univ \ R).toList.idxOf i, by
          simpa [L2] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hO hi))⟩) b →
        a = b := by
      intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      have hv := congrArg Fin.val (inrApp_inj L1 L2 hab)
      dsimp at hv
      have ha_mem : a ∈ (Finset.univ \ R).toList := Finset.mem_toList.mpr (hO ha)
      have hb_mem : b ∈ (Finset.univ \ R).toList := Finset.mem_toList.mpr (hO hb)
      have heq_opt := congrArg (fun idx => (Finset.univ \ R).toList[idx]?) hv
      have hfin : a = b := by
        simpa [List.getElem?_idxOf ha_mem, List.getElem?_idxOf hb_mem] using heq_opt
      exact Subtype.ext hfin
    rw [Finset.sum_image (fun a ha b hb => hinj2 a ha b hb)]
    have hcongr : ∑ x ∈ O_set.attach, (L1 ++ L2)[inrApp L1 L2 ⟨(Finset.univ \ R).toList.idxOf x.1, by
        simpa [L2] using List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (hO x.2))⟩] =
        ∑ x ∈ O_set.attach, f x.1 := by
      apply Finset.sum_congr rfl
      intro ⟨i, hi⟩ _
      have hmem : i ∈ (Finset.univ \ R).toList := Finset.mem_toList.mpr (hO hi)
      have hlt : (Finset.univ \ R).toList.idxOf i < L2.length := by
        simpa [L2] using List.idxOf_lt_length_iff.mpr hmem
      have h1 : (L1 ++ L2)[inrApp L1 L2 ⟨(Finset.univ \ R).toList.idxOf i, hlt⟩] =
          L2[(Finset.univ \ R).toList.idxOf i]'hlt := by
        have hlen12 : L1.length + (Finset.univ \ R).toList.idxOf i < (L1 ++ L2).length := by
          rw [List.length_append]; omega
        change (L1 ++ L2)[L1.length + (Finset.univ \ R).toList.idxOf i] =
          L2[(Finset.univ \ R).toList.idxOf i]'hlt
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      rw [h1]
      simp [L2, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)]
    rw [hcongr]
    exact Finset.sum_attach O_set f
  have hle := topKSum_ge_subset k (L1 ++ L2) hcard_union
  rw [Finset.sum_union hdisj, h1_eq, h2_eq] at hle
  linarith

/-- Theorem (Predesignated Reserve Theorem): for `1 ≤ r ≤ h/2`, there is a fixed closed-only reserve
`R` (`|R| ≤ r`) and single obligatory reservation order `ord` achieving at least `(r/h) V_h`. -/
theorem fixed_reserve_ge {n : ℕ} (inst : Instance n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ inst.h) :
    ∃ R : Finset (Fin n), R.card ≤ r ∧ ∃ ord : List (Fin n),
      ∃ π : Policy n inst.k inst.h Finset.univ,
        IsFixedReserve R ord π ∧
        ((r : ℝ) / (inst.h : ℝ)) * optV inst ≤ evalPolicy inst π (fun _ => 0) := by
  have hh_pos : 0 < inst.h := by omega
  have hσ := fun i => exists_resVal (inst.boxes i)
  let σ : Fin n → ℝ := fun i => (hσ i).choose
  have hres : ∀ i, (inst.boxes i).HasResVal (σ i) := fun i => (hσ i).choose_spec
  let B_fin : Finset (Fin n) := ((sortedMeanIdx inst).take (min n inst.h)).toFinset
  have hnodup_all : (sortedMeanIdx inst).Nodup :=
    (sortedMeanIdx_perm inst).nodup_iff.mpr (Finset.nodup_toList _)
  have hlen_all : (sortedMeanIdx inst).length = n := by
    rw [(sortedMeanIdx_perm inst).length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  have hB_fin_card : B_fin.card = min n inst.h := by
    have hnd : ((sortedMeanIdx inst).take (min n inst.h)).Nodup :=
      hnodup_all.sublist (List.take_sublist _ _)
    rw [List.toFinset_card_of_nodup hnd, List.length_take, hlen_all]
    exact Nat.min_le_left n inst.h |>.eq_or_lt |> fun _ => by omega
  let B_pad : Finset (Fin n ⊕ Fin inst.h) :=
    (Finset.range (inst.h - B_fin.card)).attach.image (fun t =>
      Sum.inr ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩)
  let B_h : Finset (Fin n ⊕ Fin inst.h) := B_fin.image Sum.inl ∪ B_pad
  have hdisj_B : Disjoint (B_fin.image Sum.inl) B_pad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
    cases hEq
  have hB_pad_card : B_pad.card = inst.h - B_fin.card := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b h; exact Subtype.ext (congrArg Fin.val (Sum.inr.inj h))
  have hB_h_card : B_h.card = inst.h := by
    rw [Finset.card_union_of_disjoint hdisj_B,
      Finset.card_image_of_injective _ Sum.inl_injective, hB_pad_card]
    omega
  let R_of : Finset (Fin n ⊕ Fin inst.h) → Finset (Fin n) := fun R_ext =>
    Finset.univ.filter fun i => Sum.inl i ∈ R_ext
  have hR_card_r : ∀ R_ext ∈ B_h.powersetCard r, (R_of R_ext).card ≤ r := by
    intro R_ext hR
    have hsub : (R_of R_ext).image Sum.inl ⊆ R_ext := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    calc (R_of R_ext).card
        = ((R_of R_ext).image Sum.inl).card := (Finset.card_image_of_injective _ Sum.inl_injective).symm
      _ ≤ R_ext.card := Finset.card_le_card hsub
      _ = r := (Finset.mem_powersetCard.mp hR).2
  have hR_card_h : ∀ R_ext ∈ B_h.powersetCard r, (R_of R_ext).card ≤ inst.h :=
    fun R_ext hR => (hR_card_r R_ext hR).trans (by omega)
  let ord_of : Finset (Fin n) → List (Fin n) := fun R =>
    ((Finset.univ : Finset (Fin n)).toList.mergeSort
      (fun a b => decide (σ b ≤ σ a))).filter (fun i => decide (i ∉ R))
  have hord_pw : ∀ R, List.Pairwise (fun a b => σ b ≤ σ a) (ord_of R) := by
    intro R
    apply List.Pairwise.filter
    have hpw := List.pairwise_mergeSort (le := fun a b : Fin n => decide (σ b ≤ σ a))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        by_cases h : σ b ≤ σ a
        · simp [h]
        · have h' : σ a ≤ σ b := le_of_not_ge h; simp [h'])
      (Finset.univ : Finset (Fin n)).toList
    exact hpw.imp (fun {a b} h => of_decide_eq_true h)
  have hord_not : ∀ R j, j ∈ R → j ∉ ord_of R := by
    intro R j hj hmem
    have := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact this hj
  have hord_mem : ∀ R i, i ∉ R → i ∈ ord_of R := by
    intro R i hiR
    dsimp [ord_of]
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true hiR⟩
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    exact Finset.mem_univ i
  let pol_of : Finset (Fin n ⊕ Fin inst.h) → Policy n inst.k inst.h Finset.univ := fun R_ext =>
    if h : (R_of R_ext).card ≤ inst.h then
      weitzmanPolicy inst (R_of R_ext) h σ (ord_of (R_of R_ext))
        Finset.univ (Finset.subset_univ _) (fun _ => 0)
    else .stop ∅ ∅ (by simp) (by simp) (by simp) (by simp)
  have hpol_eq : ∀ R_ext (hR : R_ext ∈ B_h.powersetCard r),
      pol_of R_ext = weitzmanPolicy inst (R_of R_ext) (hR_card_h R_ext hR) σ (ord_of (R_of R_ext))
        Finset.univ (Finset.subset_univ _) (fun _ => 0) := by
    intro R_ext hR
    simp only [pol_of, dite_eq_left_of_eq_true (eq_true (hR_card_h R_ext hR))]
  obtain ⟨π_opt, hπ_opt⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
  have hopt_cap : optV inst ≤
      sampleList inst Finset.univ.toList (fun ω =>
        let p := runPolicy π_opt ω
        ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) (fun _ => 0) := by
    unfold optV
    rw [← hπ_opt, ← evalCapped_eq_sampleList inst σ π_opt (fun _ => 0)]
    exact evalPolicy_le_evalCapped inst σ hres π_opt
  have hsample_append_unused : ∀ (L₁ L₂ : List (Fin n)) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ),
      (∀ j ∈ L₂, ∀ ω v, f (Function.update ω j v) = f ω) →
      sampleList inst (L₁ ++ L₂) f obs = sampleList inst L₁ f obs := by
    intro L₁ L₂ f obs hun
    induction L₁ generalizing obs with
    | nil =>
        simp only [List.nil_append, sampleList]
        exact sampleList_congr_unused inst L₂ f obs hun
    | cons i rest ih =>
        simp only [List.cons_append, sampleList]
        congr 1
        apply List.map_congr_left
        intro pv _
        rw [ih]
  let c_mem : ℕ := Nat.choose (inst.h - 1) (r - 1)
  have h_sum_pols :
      (c_mem : ℝ) * optV inst ≤
        ∑ R_ext ∈ B_h.powersetCard r, evalPolicy inst (pol_of R_ext) (fun _ => 0) := by
    let g_R : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun R ω =>
      topKSum inst.k
        (R.toList.map (fun j => (inst.boxes j).mean) ++
          ((Finset.univ \ R).toList.map fun i => Box.clippedCap (σ i) (ω i)))
    have hperm_step : ∀ (R : Finset (Fin n)),
        sampleList inst (Finset.univ \ R).toList (g_R R) (fun _ => 0) =
          sampleList inst Finset.univ.toList (g_R R) (fun _ => 0) := by
      intro R
      have hperm_univ : (Finset.univ : Finset (Fin n)).toList.Perm
          ((Finset.univ \ R).toList ++ R.toList) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
            fun x hx1 y hx2 hxy => by
              subst hxy; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx1)).2 (Finset.mem_toList.mp hx2)⟩)]
        intro x
        simp only [Finset.mem_toList, List.mem_append, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hunused : ∀ j ∈ R.toList, ∀ ω v, g_R R (Function.update ω j v) = g_R R ω := by
        intro j hj ω v
        have hjR : j ∈ R := Finset.mem_toList.mp hj
        dsimp [g_R]
        congr 2
        apply List.map_congr_left
        intro i hi
        have hij : i ≠ j := fun h => by
          subst h; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2 hjR
        rw [Function.update_of_ne hij]
      rw [sampleList_perm inst hperm_univ (Finset.nodup_toList _),
        hsample_append_unused _ _ _ _ hunused]
    have hterm_ge' : ∀ R_ext ∈ B_h.powersetCard r,
        sampleList inst Finset.univ.toList (g_R (R_of R_ext)) (fun _ => 0) ≤
          evalPolicy inst (pol_of R_ext) (fun _ => 0) := by
      intro R_ext hR
      rw [← hperm_step (R_of R_ext), hpol_eq R_ext hR]
      have hge := weitzmanPolicy_ge_sampleList inst (R_of R_ext) (hR_card_h R_ext hR) σ hres
        (ord_of (R_of R_ext)) (hord_pw _) (hord_mem _) Finset.univ (Finset.subset_univ _) (fun _ => 0)
      simpa [g_R, Finset.sdiff_self, Finset.toList_empty] using hge
    have hsum_le : ∑ R_ext ∈ B_h.powersetCard r,
        sampleList inst Finset.univ.toList (g_R (R_of R_ext)) (fun _ => 0) ≤
        ∑ R_ext ∈ B_h.powersetCard r, evalPolicy inst (pol_of R_ext) (fun _ => 0) :=
      Finset.sum_le_sum hterm_ge'
    rw [← sampleList_sum inst Finset.univ.toList (B_h.powersetCard r)
      (fun R_ext => g_R (R_of R_ext)) (fun _ => 0)] at hsum_le
    have hpt : ∀ ω : Fin n → ℝ,
        (c_mem : ℝ) * (let p := runPolicy π_opt ω;
          ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) ≤
          ∑ R_ext ∈ B_h.powersetCard r, g_R (R_of R_ext) ω := by
      intro ω
      let p := runPolicy π_opt ω
      have hp := runPolicy_spec π_opt ω
      let s := p.2.card
      have hs_le_h : s ≤ inst.h := hp.2.2.1
      have hs_le_n : s ≤ n := by
        calc s = p.2.card := rfl
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hs_le_min : s ≤ min n inst.h := le_min hs_le_n hs_le_h
      let B_s : Finset (Fin n) := ((sortedMeanIdx inst).take s).toFinset
      have hB_s_sub : B_s ⊆ B_fin := by
        intro x hx
        have hx1 : x ∈ (sortedMeanIdx inst).take s := List.mem_toFinset.mp hx
        have hsub_take : List.Sublist ((sortedMeanIdx inst).take s)
            ((sortedMeanIdx inst).take (min n inst.h)) := by
          have htake : (sortedMeanIdx inst).take s =
              ((sortedMeanIdx inst).take (min n inst.h)).take s := by
            rw [List.take_take, min_eq_left hs_le_min]
          rw [htake]
          exact List.take_sublist _ _
        exact List.mem_toFinset.mpr (hsub_take.mem hx1)
      have hB_s_card : B_s.card = s := by
        have hnd : ((sortedMeanIdx inst).take s).Nodup :=
          hnodup_all.sublist (List.take_sublist _ _)
        rw [List.toFinset_card_of_nodup hnd, List.length_take, hlen_all]
        omega
      have hp2_le_Bs : ∑ j ∈ p.2, (inst.boxes j).mean ≤ ∑ j ∈ B_s, (inst.boxes j).mean := by
        let ordSc := (sortedMeanIdx inst).filter (fun j => decide (j ∈ p.2))
        have hnodup_ordSc : ordSc.Nodup := hnodup_all.filter _
        have hperm_Sc : ordSc.Perm p.2.toList := by
          rw [List.perm_ext_iff_of_nodup hnodup_ordSc (Finset.nodup_toList _)]
          intro x; simp [ordSc, (sortedMeanIdx_perm inst).mem_iff]
        have hord_len : ordSc.length = s := by
          rw [hperm_Sc.length_eq, Finset.length_toList]
        have hfin_sum : ∀ (S : Finset (Fin n)),
            ∑ j ∈ S, (inst.boxes j).mean = (S.toList.map fun j => (inst.boxes j).mean).sum := by
          intro S
          rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList S.val]
          simp [Finset.toList]
        have h1 : ∑ j ∈ p.2, (inst.boxes j).mean =
            (((ordSc.drop 0).take s).map fun j => (inst.boxes j).mean).sum := by
          rw [hfin_sum, List.drop_zero, List.take_of_length_le (le_of_eq hord_len)]
          exact (hperm_Sc.map _).sum_eq.symm
        have h2 : ∑ j ∈ B_s, (inst.boxes j).mean =
            ((((sortedMeanIdx inst).drop 0).take s).map fun j => (inst.boxes j).mean).sum := by
          rw [hfin_sum, List.drop_zero]
          have hnd : ((sortedMeanIdx inst).take s).Nodup :=
            hnodup_all.sublist (List.take_sublist _ _)
          exact ((List.toFinset_toList hnd).map _).sum_eq
        rw [h1, h2]
        exact sublist_drop_take_sum_le (fun i => (inst.boxes i).mean)
          (fun i => (inst.boxes i).mean_nonneg)
          (List.filter_sublist : List.Sublist ordSc (sortedMeanIdx inst))
          (sortedMeanIdx_pairwise inst) 0 s
      have hterm_pt : ∀ R_ext ∈ B_h.powersetCard r,
          ∑ i ∈ p.1 \ R_of R_ext, Box.clippedCap (σ i) (ω i) +
            ∑ j ∈ R_of R_ext ∩ B_s, (inst.boxes j).mean ≤
          g_R (R_of R_ext) ω := by
        intro R_ext _
        have hcard_comb : (p.1 \ R_of R_ext).card + (R_of R_ext ∩ B_s).card ≤ inst.k := by
          have h1 : (p.1 \ R_of R_ext).card ≤ p.1.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : (R_of R_ext ∩ B_s).card ≤ B_s.card := Finset.card_le_card Finset.inter_subset_right
          have h3 : B_s.card = p.2.card := hB_s_card
          have h4 : p.1.card + p.2.card ≤ inst.k := hp.2.2.2
          omega
        exact topKSum_R_union_ge inst.k (R_of R_ext) (p.1 \ R_of R_ext) (R_of R_ext ∩ B_s)
          (fun x hx => by simp [(Finset.mem_sdiff.mp hx).2])
          Finset.inter_subset_left hcard_comb (fun i => Box.clippedCap (σ i) (ω i))
          (fun j => (inst.boxes j).mean)
      have hsum_pt : ∑ R_ext ∈ B_h.powersetCard r,
            (∑ i ∈ p.1 \ R_of R_ext, Box.clippedCap (σ i) (ω i) +
              ∑ j ∈ R_of R_ext ∩ B_s, (inst.boxes j).mean) ≤
          ∑ R_ext ∈ B_h.powersetCard r, g_R (R_of R_ext) ω :=
        Finset.sum_le_sum hterm_pt
      have hsum_split : ∑ R_ext ∈ B_h.powersetCard r,
            (∑ i ∈ p.1 \ R_of R_ext, Box.clippedCap (σ i) (ω i) +
              ∑ j ∈ R_of R_ext ∩ B_s, (inst.boxes j).mean) =
          (∑ i ∈ p.1,
            (((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext).card : ℝ) *
              Box.clippedCap (σ i) (ω i)) +
          (∑ j ∈ B_s,
            (((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext).card : ℝ) *
              (inst.boxes j).mean) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · have hite : ∑ R_ext ∈ B_h.powersetCard r,
              ∑ i ∈ p.1 \ R_of R_ext, Box.clippedCap (σ i) (ω i) =
              ∑ R_ext ∈ B_h.powersetCard r,
              ∑ i ∈ p.1, if i ∉ R_of R_ext then Box.clippedCap (σ i) (ω i) else 0 := by
            apply Finset.sum_congr rfl
            intro R_ext _
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_filter]
          rw [hite, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        · have hite : ∑ R_ext ∈ B_h.powersetCard r,
              ∑ j ∈ R_of R_ext ∩ B_s, (inst.boxes j).mean =
              ∑ R_ext ∈ B_h.powersetCard r,
              ∑ j ∈ B_s, if j ∈ R_of R_ext then (inst.boxes j).mean else 0 := by
            apply Finset.sum_congr rfl
            intro R_ext _
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
          rw [hite, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h_avoid_ge : ∀ i, c_mem ≤ ((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext).card := by
        intro i
        by_cases hiB : Sum.inl i ∈ B_h
        · have heq : ((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext) =
              ((B_h.powersetCard r).filter fun R_ext => Sum.inl i ∉ R_ext) := by
            ext R_ext; simp [R_of]
          rw [heq, card_powersetCard_filter_notMem B_h hiB r, hB_h_card]
          exact choose_symm_le inst.h r hr1 hr2
        · have heq : ((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext) = B_h.powersetCard r := by
            rw [Finset.filter_eq_self]
            intro R_ext hR hmem
            have hsub := (Finset.mem_powersetCard.mp hR).1
            exact hiB (hsub (Finset.mem_filter.mp hmem).2)
          rw [heq, Finset.card_powersetCard, hB_h_card]
          have h1 := choose_symm_le inst.h r hr1 hr2
          have h2 : Nat.choose (inst.h - 1) r ≤ Nat.choose inst.h r := by
            obtain ⟨h', hh'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : inst.h ≠ 0)
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            rw [hh', hr']
            simp only [Nat.succ_sub_one]
            rw [Nat.choose_succ_succ]
            omega
          exact h1.trans h2
      have h_hit_eq : ∀ j ∈ B_s, ((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext).card = c_mem := by
        intro j hj
        have hjB : Sum.inl j ∈ B_h := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hB_s_sub hj))
        have heq : ((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext) =
            ((B_h.powersetCard r).filter fun R_ext => Sum.inl j ∈ R_ext) := by
          ext R_ext; simp [R_of]
        rw [heq, card_powersetCard_filter_mem B_h hjB hr1, hB_h_card]
      have hclip_nonneg : ∀ i, 0 ≤ Box.clippedCap (σ i) (ω i) := fun i => le_max_left _ _
      have hsum_lower : (c_mem : ℝ) * (∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) +
            ∑ j ∈ p.2, (inst.boxes j).mean) ≤
          (∑ i ∈ p.1,
            (((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext).card : ℝ) *
              Box.clippedCap (σ i) (ω i)) +
          (∑ j ∈ B_s,
            (((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext).card : ℝ) *
              (inst.boxes j).mean) := by
        have hO_term : (c_mem : ℝ) * ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) ≤
            ∑ i ∈ p.1, (((B_h.powersetCard r).filter fun R_ext => i ∉ R_of R_ext).card : ℝ) *
              Box.clippedCap (σ i) (ω i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h_avoid_ge i)) (hclip_nonneg i)
        have hC_term : (c_mem : ℝ) * ∑ j ∈ p.2, (inst.boxes j).mean ≤
            ∑ j ∈ B_s, (((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext).card : ℝ) *
              (inst.boxes j).mean := by
          have hcongr : ∑ j ∈ B_s, (((B_h.powersetCard r).filter fun R_ext => j ∈ R_of R_ext).card : ℝ) *
                (inst.boxes j).mean =
              (c_mem : ℝ) * ∑ j ∈ B_s, (inst.boxes j).mean := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => by rw [h_hit_eq j hj]
          rw [hcongr]
          exact mul_le_mul_of_nonneg_left hp2_le_Bs (Nat.cast_nonneg _)
        linarith
      exact hsum_lower.trans (hsum_split ▸ hsum_pt)
    have havg : (c_mem : ℝ) * optV inst ≤
        sampleList inst Finset.univ.toList (fun ω =>
          ∑ R_ext ∈ B_h.powersetCard r, g_R (R_of R_ext) ω) (fun _ => 0) := by
      calc (c_mem : ℝ) * optV inst
          ≤ (c_mem : ℝ) * sampleList inst Finset.univ.toList (fun ω =>
              let p := runPolicy π_opt ω
              ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) (fun _ => 0) :=
            mul_le_mul_of_nonneg_left hopt_cap (Nat.cast_nonneg _)
        _ = sampleList inst Finset.univ.toList (fun ω =>
              (c_mem : ℝ) * (let p := runPolicy π_opt ω;
                ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean)) (fun _ => 0) :=
            (sampleList_smul inst Finset.univ.toList (c_mem : ℝ) _ (fun _ => 0)).symm
        _ ≤ sampleList inst Finset.univ.toList (fun ω =>
              ∑ R_ext ∈ B_h.powersetCard r, g_R (R_of R_ext) ω) (fun _ => 0) :=
            sampleList_mono inst Finset.univ.toList hpt (fun _ => 0)
    exact havg.trans hsum_le
  have hne : (B_h.powersetCard r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, hB_h_card]
    exact Nat.choose_pos (by omega)
  have hmul_c : (r : ℝ) * ((B_h.powersetCard r).card : ℝ) = (inst.h : ℝ) * (c_mem : ℝ) := by
    rw [Finset.card_powersetCard, hB_h_card]
    have hm := mul_choose_eq_choose_mul inst.h r hr1 (by omega)
    exact_mod_cast hm
  have hsum_target : (B_h.powersetCard r).card • (((r : ℝ) / (inst.h : ℝ)) * optV inst) ≤
      ∑ R_ext ∈ B_h.powersetCard r, evalPolicy inst (pol_of R_ext) (fun _ => 0) := by
    rw [nsmul_eq_mul]
    have hpos_h : (0 : ℝ) < (inst.h : ℝ) := Nat.cast_pos.mpr hh_pos
    have hcoeff : ((B_h.powersetCard r).card : ℝ) * ((r : ℝ) / (inst.h : ℝ)) = (c_mem : ℝ) := by
      rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos_h)]
      linarith
    have heq : ((B_h.powersetCard r).card : ℝ) * (((r : ℝ) / (inst.h : ℝ)) * optV inst) =
        (c_mem : ℝ) * optV inst := by
      rw [← mul_assoc, hcoeff]
    rw [heq]
    exact h_sum_pols
  have hex : ∃ R_ext ∈ B_h.powersetCard r,
      ((r : ℝ) / (inst.h : ℝ)) * optV inst ≤ evalPolicy inst (pol_of R_ext) (fun _ => 0) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ R_ext ∈ B_h.powersetCard r, evalPolicy inst (pol_of R_ext) (fun _ => 0) <
        ∑ _R_ext ∈ B_h.powersetCard r, (((r : ℝ) / (inst.h : ℝ)) * optV inst) :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [Finset.sum_const] at hsum_lt
    linarith
  obtain ⟨R_ext, hR_ext, hge⟩ := hex
  refine ⟨R_of R_ext, hR_card_r R_ext hR_ext, ord_of (R_of R_ext), pol_of R_ext, ?_, hge⟩
  rw [hpol_eq R_ext hR_ext]
  exact weitzmanPolicy_isFixedReserve inst (R_of R_ext) (hR_card_h R_ext hR_ext) σ
    (ord_of (R_of R_ext)) (hord_not _) Finset.univ (Finset.subset_univ _) (fun _ => 0)

theorem runPolicy_isCommitting {n k h : ℕ} (I : Finset (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U),
      IsCommitting I π → ∀ ω, (runPolicy π ω).2 ⊆ Finset.univ \ I
  | _, .stop _ _ _ _ _ _, hcomm, _ => hcomm
  | _, .inspect _ _ cont, hcomm, ω => runPolicy_isCommitting I (cont (ω _)) (hcomm.2 (ω _)) ω

/-- Sharpness of `r/h` for predesignated `r`-reserve policies (`unitCost2Inst`). -/
theorem fixed_reserve_tight (k h r : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) (_hh0 : 0 < h) (_hr : r ≤ h) :
    optV (unitCost2Inst k h hk hh) = (h : ℝ) ∧
    ∀ (R : Finset (Fin k)) (_ : R.card ≤ r) (ord : List (Fin k))
      (π : Policy k k h Finset.univ),
      IsFixedReserve R ord π →
      evalPolicy (unitCost2Inst k h hk hh) π (fun _ => 0) ≤ (r : ℝ) := by
  refine ⟨budget_ratio_tight k h hk hh, ?_⟩
  intro R hR ord π hres_pol
  have hres_neg : ∀ i : Fin k, ((unitCost2Inst k h hk hh).boxes i).HasResVal (-1) := by
    intro i
    simp [Box.HasResVal, Box.surplus, unitCost2Inst, unitCost2Box]
    norm_num
  have hle_cap := evalPolicy_le_evalCapped (unitCost2Inst k h hk hh) (fun _ => -1) hres_neg π
  rw [evalCapped_eq_sampleList (unitCost2Inst k h hk hh) (fun _ => -1) π (fun _ => 0)] at hle_cap
  have hpt : ∀ ω : Fin k → ℝ,
      (let p := runPolicy π ω
       ∑ i ∈ p.1, Box.clippedCap (-1) (ω i) + ∑ j ∈ p.2, ((unitCost2Inst k h hk hh).boxes j).mean) ≤
      (r : ℝ) := by
    intro ω
    let p := runPolicy π ω
    have hcomm : p.2 ⊆ Finset.univ \ (Finset.univ \ R) :=
      runPolicy_isCommitting (Finset.univ \ R) π hres_pol.1 ω
    have hp2_sub : p.2 ⊆ R := by
      intro j hj
      have hj1 := hcomm hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hj1
      exact hj1
    have hclip_le : ∀ i, Box.clippedCap (-1) (ω i) ≤ 0 := by
      intro i; unfold Box.clippedCap; exact max_le le_rfl ((min_le_right (ω i) (-1)).trans (by norm_num))
    have hsum1 : ∑ i ∈ p.1, Box.clippedCap (-1) (ω i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hclip_le i
    have hmean1 : ∀ j : Fin k, ((unitCost2Inst k h hk hh).boxes j).mean = 1 := by
      intro j; simp [Box.mean, unitCost2Inst, unitCost2Box]
    have hsum2 : ∑ j ∈ p.2, ((unitCost2Inst k h hk hh).boxes j).mean ≤ (r : ℝ) := by
      calc ∑ j ∈ p.2, ((unitCost2Inst k h hk hh).boxes j).mean
          = (p.2.card : ℝ) := by simp [hmean1]
        _ ≤ (R.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hp2_sub)
        _ ≤ (r : ℝ) := Nat.cast_le.mpr hR
    linarith
  calc evalPolicy (unitCost2Inst k h hk hh) π (fun _ => 0)
      ≤ sampleList (unitCost2Inst k h hk hh) Finset.univ.toList (fun ω =>
          let p := runPolicy π ω
          ∑ i ∈ p.1, Box.clippedCap (-1) (ω i) +
            ∑ j ∈ p.2, ((unitCost2Inst k h hk hh).boxes j).mean) (fun _ => 0) := hle_cap
    _ ≤ sampleList (unitCost2Inst k h hk hh) Finset.univ.toList (fun _ => (r : ℝ)) (fun _ => 0) :=
        sampleList_mono (unitCost2Inst k h hk hh) Finset.univ.toList hpt (fun _ => 0)
    _ = (r : ℝ) := sampleList_const (unitCost2Inst k h hk hh) Finset.univ.toList (r : ℝ) (fun _ => 0)

theorem evalPolicy_IsFixedSample_le {n : ℕ} (inst : Instance n) (M : Finset (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ),
      IsFixedSample M π →
      evalPolicy inst π obs ≤
        sampleList inst (M ∩ U).toList
          (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω) obs -
          ∑ i ∈ M ∩ U, (inst.boxes i).cost
  | U, .stop S_open S_closed ho hc hh ht, obs, ⟨hdisj, _⟩ => by
      have hMU : M ∩ U = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      have hU_eq : (Finset.univ \ U) ∪ M = Finset.univ \ U := by
        apply Finset.union_eq_left.mpr
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact Finset.disjoint_left.mp hdisj hx
      rw [hMU, Finset.toList_empty, Finset.sum_empty, sub_zero, hU_eq]
      simp only [sampleList, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]
      exact stopVal_ge inst obs ho hc hh ht
  | U, .inspect i hi cont, obs, ⟨hiM, hcont⟩ => by
      have hiMU : i ∈ M ∩ U := Finset.mem_inter.mpr ⟨hiM, hi⟩
      rw [sampleList_erase_eq inst hiMU]
      have her_eq : (M ∩ U).erase i = M ∩ (U.erase i) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_inter]; tauto
      have hUnion_set : (Finset.univ \ U.erase i) ∪ M = (Finset.univ \ U) ∪ M := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and]
        by_cases hxi : x = i
        · subst hxi; simp [hiM]
        · simp [hxi]
      have hcost_eq : ∑ j ∈ M ∩ U, (inst.boxes j).cost =
          (inst.boxes i).cost + ∑ j ∈ M ∩ U.erase i, (inst.boxes j).cost := by
        rw [← Finset.add_sum_erase (M ∩ U) _ hiMU, her_eq]
      rw [her_eq, hcost_eq]
      simp only [evalPolicy]
      have hind : ∀ pv ∈ (inst.boxes i).support,
          pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤
            pv.1 * (sampleList inst (M ∩ U.erase i).toList
              (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω)
              (Function.update obs i pv.2) -
              ∑ j ∈ M ∩ U.erase i, (inst.boxes j).cost) := by
        intro pv hpv
        have hrec := evalPolicy_IsFixedSample_le inst M (cont pv.2)
          (Function.update obs i pv.2) (hcont pv.2)
        rw [hUnion_set] at hrec
        exact mul_le_mul_of_nonneg_left hrec ((inst.boxes i).prob_nonneg pv hpv)
      have hsum := list_sum_map_le (inst.boxes i).support hind
      have hsplit : ((inst.boxes i).support.map fun pv =>
          pv.1 * (sampleList inst (M ∩ U.erase i).toList
            (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω)
            (Function.update obs i pv.2) -
            ∑ j ∈ M ∩ U.erase i, (inst.boxes j).cost)).sum =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * sampleList inst (M ∩ U.erase i).toList
              (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω)
              (Function.update obs i pv.2)).sum -
            ∑ j ∈ M ∩ U.erase i, (inst.boxes j).cost := by
        have h1 : ∀ (L : List (ℝ × ℝ)) (c : ℝ),
            (L.map fun pv => pv.1 * (sampleList inst (M ∩ U.erase i).toList
              (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω)
              (Function.update obs i pv.2) - c)).sum =
            (L.map fun pv => pv.1 * sampleList inst (M ∩ U.erase i).toList
              (fun ω => stopVal inst (Finset.univ \ ((Finset.univ \ U) ∪ M)) ω)
              (Function.update obs i pv.2)).sum -
              (L.map Prod.fst).sum * c := by
          intro L c
          induction L with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [h1, (inst.boxes i).prob_sum, one_mul]
      linarith

/-- Bernoulli box paying `1` with probability `p` and `0` otherwise, at cost `c`. -/
def binBox (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) : Box where
  cost := c
  support := [(p, 1), (1 - p, 0)]
  cost_nonneg := hc
  prob_nonneg := by
    intro pv hpv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpv
    rcases hpv with rfl | rfl <;> linarith
  prize_nonneg := by
    intro pv hpv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpv
    rcases hpv with rfl | rfl <;> norm_num
  prob_sum := by simp

def binInst (n k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) (p c : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) : Instance n where
  boxes := fun _ => binBox p c hp0 hp1 hc
  k := k
  h := h
  hk := hk
  hh := hh

def binExpSum (m : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℝ) * p ^ t * (1 - p) ^ (m - t) * f t

theorem binExpSum_succ (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binExpSum (m + 1) p f =
      p * binExpSum m p (fun t => f (t + 1)) + (1 - p) * binExpSum m p f := by
  unfold binExpSum
  rw [Finset.sum_range_succ' (n := m + 1), Nat.choose_zero_right, Nat.cast_one, pow_zero,
    Nat.sub_zero, one_mul, one_mul]
  have hsplit : ∑ t ∈ Finset.range (m + 1),
      (Nat.choose (m + 1) (t + 1) : ℝ) * p ^ (t + 1) * (1 - p) ^ (m + 1 - (t + 1)) * f (t + 1) =
      (∑ t ∈ Finset.range (m + 1),
        (Nat.choose m t : ℝ) * p ^ (t + 1) * (1 - p) ^ (m - t) * f (t + 1)) +
      (∑ t ∈ Finset.range (m + 1),
        (Nat.choose m (t + 1) : ℝ) * p ^ (t + 1) * (1 - p) ^ (m - t) * f (t + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [hsplit]
  have h1 : ∑ t ∈ Finset.range (m + 1),
      (Nat.choose m t : ℝ) * p ^ (t + 1) * (1 - p) ^ (m - t) * f (t + 1) =
      p * ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℝ) * p ^ t * (1 - p) ^ (m - t) * f (t + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_succ]; ring
  have h2 : (1 - p) ^ (m + 1) * f 0 +
      ∑ t ∈ Finset.range (m + 1),
        (Nat.choose m (t + 1) : ℝ) * p ^ (t + 1) * (1 - p) ^ (m - t) * f (t + 1) =
      (1 - p) * ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℝ) * p ^ t * (1 - p) ^ (m - t) * f t := by
    rw [Finset.sum_range_succ (n := m)]
    have hm_zero : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
    rw [hm_zero, Nat.cast_zero]
    simp only [zero_mul, add_zero]
    rw [Finset.mul_sum, Finset.sum_range_succ' (n := m)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
    rw [add_comm ((1 - p) ^ (m + 1) * f 0)]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have htm : t < m := Finset.mem_range.mp ht
      have hsub : m - t = (m - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    · rw [pow_succ]; ring
  linarith

theorem binExpSum_const (m : ℕ) (p c : ℝ) : binExpSum m p (fun _ => c) = c := by
  induction m with
  | zero => simp [binExpSum]
  | succ m ih =>
      rw [binExpSum_succ]
      have ih1 : binExpSum m p (fun t => (fun _ => c) (t + 1)) = c := ih
      rw [ih1]; ring

theorem binExpSum_linear (m : ℕ) (p : ℝ) : binExpSum m p (fun t => (t : ℝ)) = (m : ℝ) * p := by
  induction m with
  | zero => simp [binExpSum]
  | succ m ih =>
      rw [binExpSum_succ]
      have h1 : binExpSum m p (fun t => ((t + 1 : ℕ) : ℝ)) =
          binExpSum m p (fun t => (t : ℝ)) + binExpSum m p (fun _ => 1) := by
        unfold binExpSum
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [h1, binExpSum_const, ih]
      push_cast
      ring

theorem binExpSum_mono (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℕ → ℝ}
    (hfg : ∀ t ≤ m, f t ≤ g t) : binExpSum m p f ≤ binExpSum m p g := by
  unfold binExpSum
  apply Finset.sum_le_sum
  intro t ht
  have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hcoeff : 0 ≤ (Nat.choose m t : ℝ) * p ^ t * (1 - p) ^ (m - t) := by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  exact mul_le_mul_of_nonneg_left (hfg t htm) hcoeff

theorem sampleList_mono_supp {n : ℕ} (inst : Instance n) :
    ∀ (L : List (Fin n)) (_ : L.Nodup) (f g : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ),
      (∀ ω, (∀ i ∈ L, ω i ∈ (inst.boxes i).support.map Prod.snd) →
        (∀ j ∉ L, ω j = obs j) → f ω ≤ g ω) →
      sampleList inst L f obs ≤ sampleList inst L g obs
  | [], _, f, g, obs, hfg => hfg obs (fun _ h => by simp at h) (fun _ _ => rfl)
  | i :: rest, hnd, f, g, obs, hfg => by
      have hi_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      unfold sampleList
      apply list_sum_map_le
      intro pv hpv
      refine mul_le_mul_of_nonneg_left ?_ ((inst.boxes i).prob_nonneg pv hpv)
      apply sampleList_mono_supp inst rest hnd_rest f g (Function.update obs i pv.2)
      intro ω hω hrest
      apply hfg ω
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hjr
        · have hωj : ω j = pv.2 := by simpa using hrest j hi_rest
          rw [hωj]
          exact List.mem_map_of_mem hpv
        · exact hω j hjr
      · intro j hj
        have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
        rw [hrest j hjr, Function.update_of_ne hji]

theorem sampleList_binExp {n k h : ℕ} (hk : 1 ≤ k) (hh : h ≤ k) (p c : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) :
    ∀ (L : List (Fin n)) (_ : L.Nodup) (f : ℕ → ℝ) (obs : Fin n → ℝ),
      sampleList (binInst n k h hk hh p c hp0 hp1 hc) L
        (fun ω => f (L.filter (fun i => decide (ω i = 1))).length) obs =
        binExpSum L.length p f
  | [], _, f, obs => by simp [sampleList, binExpSum]
  | x :: rest, hnd, f, obs => by
      have hx_rest : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      simp only [sampleList, binInst, binBox, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons]
      have hcongr1 : sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
          (fun ω => f ((x :: rest).filter (fun j => decide (ω j = 1))).length)
          (Function.update obs x 1) =
          sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
            (fun ω => f ((rest.filter (fun j => decide (ω j = 1))).length + 1))
            (Function.update obs x 1) := by
        apply sampleList_congr_eq_on
        intro ω hω
        have hωx : ω x = 1 := by simpa using hω x hx_rest
        simp [hωx]
      have hcongr0 : sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
          (fun ω => f ((x :: rest).filter (fun j => decide (ω j = 1))).length)
          (Function.update obs x 0) =
          sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
            (fun ω => f (rest.filter (fun j => decide (ω j = 1))).length)
            (Function.update obs x 0) := by
        apply sampleList_congr_eq_on
        intro ω hω
        have hωx : ω x = 0 := by simpa using hω x hx_rest
        have hne : ω x ≠ 1 := by linarith
        simp [hne]
      change p * sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
          (fun ω => f ((x :: rest).filter (fun j => decide (ω j = 1))).length)
          (Function.update obs x 1) +
        (1 - p) * sampleList (binInst n k h hk hh p c hp0 hp1 hc) rest
          (fun ω => f ((x :: rest).filter (fun j => decide (ω j = 1))).length)
          (Function.update obs x 0) = binExpSum (rest.length + 1) p f
      rw [hcongr1, hcongr0,
        sampleList_binExp hk hh p c hp0 hp1 hc rest hnd_rest (fun t => f (t + 1)) _,
        sampleList_binExp hk hh p c hp0 hp1 hc rest hnd_rest f _,
        binExpSum_succ]

def greedyBinPolicy {n k h : ℕ} (hk : 1 ≤ k) :
    (L : List (Fin n)) → (U S_open : Finset (Fin n)) →
    S_open ⊆ Finset.univ \ U → S_open.card ≤ k →
    Policy n k h U
  | [], U, S_open, ho, hcard =>
      .stop S_open ∅ ho (Finset.empty_subset _) (Nat.zero_le _) (by simpa using hcard)
  | i :: rest, U, S_open, ho, hcard =>
      if hlt : S_open.card < k then
        if hi : i ∈ U then
          .inspect i hi fun v =>
            if hv : 1 ≤ v then
              let S' := insert i S_open
              have ho' : S' ⊆ Finset.univ \ U.erase i := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxS
                · simp
                · have hxU := ho hxS
                  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and] at hxU ⊢
                  intro h; exact hxU h.2
              have hcard' : S'.card ≤ k := by
                dsimp only [S']
                by_cases hiS : i ∈ S_open
                · rw [Finset.insert_eq_of_mem hiS]; exact hcard
                · rw [Finset.card_insert_of_notMem hiS]; omega
              greedyBinPolicy hk rest (U.erase i) S' ho' hcard'
            else
              have ho' : S_open ⊆ Finset.univ \ U.erase i := by
                intro x hx
                have hxU := ho hx
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and] at hxU ⊢
                intro h; exact hxU h.2
              greedyBinPolicy hk rest (U.erase i) S_open ho' hcard
        else .stop S_open ∅ ho (Finset.empty_subset _) (Nat.zero_le _) (by simpa using hcard)
      else .stop S_open ∅ ho (Finset.empty_subset _) (Nat.zero_le _) (by simpa using hcard)

theorem eval_greedyBinPolicy {n k h : ℕ} (hk : 1 ≤ k) (hh : h ≤ k) (p δ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ (L : List (Fin n)) (U S_open : Finset (Fin n))
      (_hLU : ∀ x, x ∈ L ↔ x ∈ U) (_hnd : L.Nodup)
      (ho : S_open ⊆ Finset.univ \ U) (hcard : S_open.card ≤ k) (obs : Fin n → ℝ),
      evalPolicy (binInst n k h hk hh p (p * (1 - δ)) hp0 hp1
        (mul_nonneg hp0 (sub_nonneg.mpr hδ1)))
        (greedyBinPolicy hk L U S_open ho hcard) obs =
        ∑ j ∈ S_open, obs j +
          δ * binExpSum L.length p (fun t => ((min t (k - S_open.card) : ℕ) : ℝ))
  | [], U, S_open, _, _, ho, hcard, obs => by
      simp [greedyBinPolicy, evalPolicy, binExpSum]
  | i :: rest, U, S_open, hLU, hnd, ho, hcard, obs => by
      have hi : i ∈ U := (hLU i).mp (by simp)
      have hi_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hLU_er : ∀ x, x ∈ rest ↔ x ∈ U.erase i := by
        intro x
        rw [Finset.mem_erase, ← hLU x]
        constructor
        · intro hx; exact ⟨fun h => hi_rest (h ▸ hx), List.mem_cons_of_mem _ hx⟩
        · rintro ⟨hne, hx⟩; rcases List.mem_cons.mp hx with rfl | hr; exact False.elim (hne rfl); exact hr
      have hiS : i ∉ S_open := fun h => (Finset.mem_sdiff.mp (ho h)).2 hi
      by_cases hlt : S_open.card < k
      · unfold greedyBinPolicy
        simp only [hlt, hi, ↓reduceDIte, evalPolicy, binInst, binBox, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, List.length_cons]
        have h1 : (1 : ℝ) ≤ 1 := le_rfl
        have h0 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        simp only [h1, ↓reduceDIte, h0]
        have ho1 : insert i S_open ⊆ Finset.univ \ U.erase i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · simp
          · have hxU := ho hxS
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and] at hxU ⊢
            intro h; exact hxU h.2
        have hcard1 : (insert i S_open).card ≤ k := by
          rw [Finset.card_insert_of_notMem hiS]; omega
        have ho0 : S_open ⊆ Finset.univ \ U.erase i := by
          intro x hx
          have hxU := ho hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and] at hxU ⊢
          intro h; exact hxU h.2
        have ih1 := eval_greedyBinPolicy hk hh p δ hp0 hp1 hδ0 hδ1 rest (U.erase i)
          (insert i S_open) hLU_er hnd_rest
        have ih0 := eval_greedyBinPolicy hk hh p δ hp0 hp1 hδ0 hδ1 rest (U.erase i)
          S_open hLU_er hnd_rest
        have ih1' : evalPolicy (binInst n k h hk hh p (p * (1 - δ)) hp0 hp1
              (mul_nonneg hp0 (sub_nonneg.mpr hδ1)))
            (greedyBinPolicy hk rest (U.erase i) (insert i S_open) ho1 hcard1) (Function.update obs i 1) =
            ∑ j ∈ insert i S_open, Function.update obs i 1 j +
              δ * binExpSum rest.length p (fun t => ((min t (k - (insert i S_open).card) : ℕ) : ℝ)) :=
          ih1 ho1 hcard1 (Function.update obs i 1)
        have ih0' : evalPolicy (binInst n k h hk hh p (p * (1 - δ)) hp0 hp1
              (mul_nonneg hp0 (sub_nonneg.mpr hδ1)))
            (greedyBinPolicy hk rest (U.erase i) S_open ho0 hcard) (Function.update obs i 0) =
            ∑ j ∈ S_open, Function.update obs i 0 j +
              δ * binExpSum rest.length p (fun t => ((min t (k - S_open.card) : ℕ) : ℝ)) :=
          ih0 ho0 hcard (Function.update obs i 0)
        have hsum_ins : ∑ j ∈ insert i S_open, Function.update obs i 1 j =
            1 + ∑ j ∈ S_open, obs j := by
          rw [Finset.sum_insert hiS, Function.update_self]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hiS (h ▸ hj)
          rw [Function.update_of_ne hji]
        have hsum_keep : ∑ j ∈ S_open, Function.update obs i 0 j = ∑ j ∈ S_open, obs j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hiS (h ▸ hj)
          rw [Function.update_of_ne hji]
        have hcard_ins : k - (insert i S_open).card = k - S_open.card - 1 := by
          rw [Finset.card_insert_of_notMem hiS]; omega
        change p * evalPolicy (binInst n k h hk hh p (p * (1 - δ)) hp0 hp1 (mul_nonneg hp0 (sub_nonneg.mpr hδ1)))
              (greedyBinPolicy hk rest (U.erase i) (insert i S_open) ho1 hcard1)
              (Function.update obs i 1) +
            (1 - p) * evalPolicy (binInst n k h hk hh p (p * (1 - δ)) hp0 hp1 (mul_nonneg hp0 (sub_nonneg.mpr hδ1)))
              (greedyBinPolicy hk rest (U.erase i) S_open ho0 hcard)
              (Function.update obs i 0) - p * (1 - δ) = _
        rw [ih1', ih0', hsum_ins, hsum_keep, hcard_ins, binExpSum_succ]
        have hsucc_eq : binExpSum rest.length p (fun t => ((min (t + 1) (k - S_open.card) : ℕ) : ℝ)) =
            binExpSum rest.length p (fun t => ((min t (k - S_open.card - 1) : ℕ) : ℝ)) + 1 := by
          have hfn : (fun t => ((min (t + 1) (k - S_open.card) : ℕ) : ℝ)) =
              (fun t => ((min t (k - S_open.card - 1) : ℕ) : ℝ) + 1) := by
            ext t
            have hr1 : k - S_open.card = (k - S_open.card - 1) + 1 := by omega
            rw [hr1]
            push_cast [Nat.succ_min_succ]
            ring
          rw [hfn]
          unfold binExpSum
          have hadd : ∑ t ∈ Finset.range (rest.length + 1),
              (Nat.choose rest.length t : ℝ) * p ^ t * (1 - p) ^ (rest.length - t) *
                (((min t (k - S_open.card - 1) : ℕ) : ℝ) + 1) =
              binExpSum rest.length p (fun t => ((min t (k - S_open.card - 1) : ℕ) : ℝ)) +
                binExpSum rest.length p (fun _ => 1) := by
            unfold binExpSum
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _; ring
          rw [hadd, binExpSum_const]
          rfl
        rw [hsucc_eq]
        ring
      · unfold greedyBinPolicy
        have hkeq : k - S_open.card = 0 := by omega
        simp only [hlt, ↓reduceDIte, evalPolicy]
        have hzero : binExpSum (i :: rest).length p (fun t => ((min t (k - S_open.card) : ℕ) : ℝ)) = 0 := by
          have hfn : (fun t => ((min t (k - S_open.card) : ℕ) : ℝ)) = (fun _ => (0 : ℝ)) := by
            ext t; rw [hkeq, Nat.min_zero, Nat.cast_zero]
          rw [hfn]
          exact binExpSum_const (i :: rest).length p 0
        rw [hzero, mul_zero, add_zero]
        simp only [Finset.sum_empty, add_zero]

theorem one_sub_inv_pow_le_half (n : ℕ) (hn : 1 ≤ n) : (1 - (1 : ℝ) / n) ^ n ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 - (1 : ℝ) / n) * (1 + (1 : ℝ) / n) ≤ 1 := by
    have : (1 - (1 : ℝ) / n) * (1 + (1 : ℝ) / n) = 1 - (1 / n) ^ 2 := by ring
    rw [this]; linarith [sq_nonneg ((1 : ℝ) / n)]
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / n := by
    have : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (le_of_lt hn0)
    linarith
  have hnonneg2 : 0 ≤ 1 + (1 : ℝ) / n := by positivity
  have hpow : (1 - (1 : ℝ) / n) ^ n * (1 + (1 : ℝ) / n) ^ n ≤ 1 := by
    rw [← mul_pow]
    calc ((1 - (1 : ℝ) / n) * (1 + (1 : ℝ) / n)) ^ n ≤ 1 ^ n :=
          pow_le_pow_left₀ (mul_nonneg hnonneg hnonneg2) h1 n
      _ = 1 := one_pow n
  have hbern : (2 : ℝ) ≤ (1 + (1 : ℝ) / n) ^ n := by
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    have hneg2 : (-2 : ℝ) ≤ 1 / n := by linarith
    have h := one_add_mul_le_pow hneg2 n
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hn0)
    linarith
  nlinarith

theorem one_sub_inv_pow_ge_quarter : ∀ n : ℕ, 2 ≤ n → (1 : ℝ) / 4 ≤ (1 - (1 : ℝ) / n) ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by norm_num
  | m + 3, _ => by
      have ih := one_sub_inv_pow_ge_quarter (m + 2) (by omega)
      let n := m + 2
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn2_sub : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      have hdiv : (1 - (1 : ℝ) / (n + 1)) / (1 - (1 : ℝ) / n) = 1 + 1 / ((n : ℝ) ^ 2 - 1) := by
        have hnm : (n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hn2_sub, hnm]
        ring
      have hbern : (1 + (1 : ℝ) / n) ≤ (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n := by
        have hneg2 : (-2 : ℝ) ≤ 1 / ((n : ℝ) ^ 2 - 1) := by
          have : 0 ≤ 1 / ((n : ℝ) ^ 2 - 1) := div_nonneg zero_le_one (le_of_lt hn2_sub)
          linarith
        have h := one_add_mul_le_pow hneg2 n
        have hle : (1 : ℝ) / n ≤ (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) := by
          rw [mul_one_div, div_le_div_iff₀ hn_pos hn2_sub]
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          nlinarith
        linarith
      have hstep : (1 - (1 : ℝ) / n) ^ n ≤ (1 - (1 : ℝ) / (n + 1)) ^ (n + 1) := by
        have hpos_a : 0 < 1 - (1 : ℝ) / n := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          rw [sub_pos, div_lt_one hn_pos]; linarith
        have hratio : ((1 - (1 : ℝ) / (n + 1)) / (1 - (1 : ℝ) / n)) ^ n =
            (1 - (1 : ℝ) / (n + 1)) ^ n / (1 - (1 : ℝ) / n) ^ n := div_pow _ _ _
        rw [← hdiv, hratio] at hbern
        have hmul : (1 + (1 : ℝ) / n) * (1 - (1 : ℝ) / (n + 1)) = 1 := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
        have h1 : 1 ≤ ((1 - (1 : ℝ) / (n + 1)) ^ n / (1 - (1 : ℝ) / n) ^ n) * (1 - (1 : ℝ) / (n + 1)) := by
          nth_rw 1 [← hmul]
          have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right hbern (sub_nonneg.mpr (div_le_one_of_le₀ h1n (le_of_lt hn1_pos)))
        have hpos_an : 0 < (1 - (1 : ℝ) / n) ^ n := pow_pos hpos_a n
        rw [div_mul_eq_mul_div, one_le_div hpos_an] at h1
        change (1 - (1 : ℝ) / (n : ℝ)) ^ n ≤ (1 - (1 : ℝ) / (n + 1 : ℝ)) ^ (n + 1)
        simpa [pow_succ] using h1
      have hstep' : (1 - (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) ≤
          (1 - (1 : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (m + 3) := by
        convert hstep using 2
        push_cast [n]; ring
      exact ih.trans hstep'

theorem descFactorial_ge_half_pow (m k : ℕ) (hm : 2 * k ≤ m) :
    ((m / 2 : ℝ) ^ k) ≤ (Nat.descFactorial m k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      have hk1 : (m / 2 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
        have hkm : k ≤ m / 2 := by omega
        have hsub : m ≤ 2 * (m - k) := by omega
        have hr : (m : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
      have hih := ih (by omega)
      calc (m / 2 : ℝ) ^ k * (m / 2 : ℝ)
          ≤ (Nat.descFactorial m k : ℝ) * (m / 2 : ℝ) := mul_le_mul_of_nonneg_right hih (by positivity)
        _ ≤ (Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _)
        _ = ((m - k : ℕ) : ℝ) * (Nat.descFactorial m k : ℝ) := mul_comm _ _

theorem binInst_sampleList_stopVal_le {n k h : ℕ} (hk : 1 ≤ k) (hh : h ≤ k)
    (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) (M : Finset (Fin n)) :
    sampleList (binInst n k h hk hh p c hp0 hp1 hc) M.toList
        (fun ω => stopVal (binInst n k h hk hh p c hp0 hp1 hc) (Finset.univ \ M) ω) (fun _ => 0) ≤
      binExpSum M.card p (fun t => (min t k : ℝ) + (h : ℝ) * p) := by
  let inst := binInst n k h hk hh p c hp0 hp1 hc
  have hmean : ∀ j : Fin n, (inst.boxes j).mean = p := by
    intro j; simp [Box.mean, inst, binInst, binBox]
  have hpt : ∀ ω : Fin n → ℝ,
      (∀ i ∈ M.toList, ω i ∈ (inst.boxes i).support.map Prod.snd) →
      (∀ j ∉ M.toList, ω j = 0) →
      stopVal inst (Finset.univ \ M) ω ≤
        (min (M.toList.filter (fun i => decide (ω i = 1))).length k : ℝ) + (h : ℝ) * p := by
    intro ω hω _
    obtain ⟨So, Sc, ho, _, hh', ht, heq⟩ :=
      stopVal_attained inst (Finset.univ \ M) ω
    rw [heq]
    have hSo_sub : So ⊆ M := by
      intro x hx
      have hx1 := ho hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hx1
      exact hx1
    have hSo_split : ∑ i ∈ So, ω i = (So.filter (fun i => ω i = 1)).card := by
      have hite : ∑ i ∈ So, ω i = ∑ i ∈ So, if ω i = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have him := hω i (Finset.mem_toList.mpr (hSo_sub hi))
        simp only [inst, binInst, binBox, List.map_cons, List.map_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at him
        rcases him with h1 | h0
        · simp [h1]
        · simp [h0]
      rw [hite, Finset.sum_boole]
    have hSo_le1 : (So.filter (fun i => ω i = 1)).card ≤
        (M.toList.filter (fun i => decide (ω i = 1))).length := by
      have hsub : So.filter (fun i => ω i = 1) ⊆ M.filter (fun i => ω i = 1) :=
        Finset.filter_subset_filter _ hSo_sub
      have hcard_eq : (M.filter (fun i => ω i = 1)).card =
          (M.toList.filter (fun i => decide (ω i = 1))).length := by
        have hnd : (M.toList.filter (fun i => decide (ω i = 1))).Nodup :=
          (Finset.nodup_toList M).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext x; simp
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    have hSo_le2 : (So.filter (fun i => ω i = 1)).card ≤ k := by
      have hSo_k : So.card ≤ k := by
        have h_ht : So.card + Sc.card ≤ inst.k := ht
        dsimp [inst, binInst] at h_ht
        omega
      exact (Finset.card_filter_le _ _).trans hSo_k
    have hSc_le : ∑ j ∈ Sc, (inst.boxes j).mean ≤ (h : ℝ) * p := by
      calc ∑ j ∈ Sc, (inst.boxes j).mean
          = (Sc.card : ℝ) * p := by simp [hmean]
        _ ≤ (h : ℝ) * p := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh') hp0
    have hmin_nat : ((So.filter (fun i => ω i = 1)).card : ℝ) ≤
        (min (M.toList.filter (fun i => decide (ω i = 1))).length k : ℝ) := by
      exact_mod_cast le_min hSo_le1 hSo_le2
    linarith
  have hmono := sampleList_mono_supp inst M.toList (Finset.nodup_toList M)
    (fun ω => stopVal inst (Finset.univ \ M) ω)
    (fun ω => (min (M.toList.filter (fun i => decide (ω i = 1))).length k : ℝ) + (h : ℝ) * p)
    (fun _ => 0) hpt
  rw [sampleList_binExp hk hh p c hp0 hp1 hc M.toList (Finset.nodup_toList M)
    (fun t => (min t k : ℝ) + (h : ℝ) * p) (fun _ => 0), Finset.length_toList] at hmono
  exact hmono

/-- Theorem (Fixed Nonadaptive Set Infimum = 0): for any `k ≥ 1`, `h ≤ k`, `ε > 0`, there is an instance
with `V_h > 0` where every ex ante fixed sample `M` earns strictly less than `ε * V_h`. -/
theorem fixed_sample_inf_zero (k h : ℕ) (hk : 1 ≤ k) (hh : h ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ inst : Instance n, inst.k = k ∧ inst.h = h ∧ 0 < optV inst ∧
      (∀ M : Finset (Fin n), fixedSampleVal inst M < ε * optV inst) ∧
      (∀ (M : Finset (Fin n)) (π : Policy n inst.k inst.h Finset.univ),
        IsFixedSample M π → evalPolicy inst π (fun _ => 0) < ε * optV inst) := by
  let η : ℝ := min ((1 : ℝ) / 2) (ε / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : 4 * η ≤ ε / 2 := by
    have : η ≤ ε / 8 := min_le_right _ _
    linarith
  let C₀ : ℝ := (η / 2) ^ (k + 1) / (4 * ((Nat.factorial (k + 1) : ℕ) : ℝ))
  have hC₀_pos : 0 < C₀ := by
    have hfac : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  let B_req : ℝ := max (2 : ℝ) (max (((2 * k + 2 : ℕ) : ℝ) / η) (((k : ℝ) + 1) / C₀))
  obtain ⟨s, hs_gt⟩ := exists_nat_gt B_req
  have hs_ge2 : 2 ≤ s := by
    have : (2 : ℝ) < (s : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs_gt
    exact_mod_cast le_of_lt this
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs_eta : ((2 * k + 2 : ℕ) : ℝ) / η < (s : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs_gt
  have hs_C₀ : ((k : ℝ) + 1) / C₀ < (s : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs_gt
  let n : ℕ := s ^ 2
  have hn4 : 4 ≤ n := by
    calc 4 = 2 * 2 := rfl
      _ ≤ s * s := Nat.mul_le_mul hs_ge2 hs_ge2
      _ = s ^ 2 := (sq s).symm
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  let p : ℝ := (1 : ℝ) / n
  let δ : ℝ := (1 : ℝ) / s
  let c : ℝ := p * (1 - δ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn1
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast (le_trans (by omega : 1 ≤ 2) hs_ge2)
  have hc0 : 0 ≤ c := mul_nonneg hp0 (sub_nonneg.mpr hδ1)
  let inst := binInst n k h hk hh p c hp0 hp1 hc0
  have hδ_pos : 0 < δ := by positivity
  have hopt_lb : (1 / 2 : ℝ) * δ ≤ optV inst := by
    let π_g : Policy n k h Finset.univ := greedyBinPolicy hk (Finset.univ : Finset (Fin n)).toList
      Finset.univ ∅ (by simp) (by simp)
    have hev : evalPolicy inst π_g (fun _ => 0) =
        δ * binExpSum (Finset.univ : Finset (Fin n)).toList.length p
          (fun t => ((min t k : ℕ) : ℝ)) := by
      have h := eval_greedyBinPolicy hk hh p δ hp0 hp1 hδ0 hδ1
        (Finset.univ : Finset (Fin n)).toList Finset.univ ∅
        (fun x => by simp) (Finset.nodup_toList _) (by simp) (by simp) (fun _ => 0)
      convert h using 2
      · rfl
      · simp
    have hlen_univ : (Finset.univ : Finset (Fin n)).toList.length = n := by
      simp [Finset.length_toList]
    rw [hlen_univ] at hev
    have hmin_ge : binExpSum n p (fun t => if t = 0 then (0 : ℝ) else 1) ≤
        binExpSum n p (fun t => ((min t k : ℕ) : ℝ)) := by
      apply binExpSum_mono n hp0 hp1
      intro t _
      cases t with
      | zero => simp
      | succ t' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact_mod_cast le_min (Nat.succ_pos t') hk
    have hbin_one : binExpSum n p (fun t => if t = 0 then (0 : ℝ) else 1) = 1 - (1 - p) ^ n := by
      have hadd : binExpSum n p (fun t => if t = 0 then (0 : ℝ) else 1) +
          binExpSum n p (fun t => if t = 0 then (1 : ℝ) else 0) = binExpSum n p (fun _ => 1) := by
        unfold binExpSum
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        dsimp only
        split_ifs <;> ring
      have hzero : binExpSum n p (fun t => if t = 0 then (1 : ℝ) else 0) = (1 - p) ^ n := by
        unfold binExpSum
        rw [Finset.sum_eq_single 0]
        · simp
        · intro t _ ht0; simp [ht0]
        · intro h0; simp at h0
      rw [binExpSum_const, hzero] at hadd
      linarith
    have hpow_le : (1 - p) ^ n ≤ 1 / 2 := by simpa [p] using one_sub_inv_pow_le_half n hn1
    have hge_half : (1 / 2 : ℝ) ≤ binExpSum n p (fun t => ((min t k : ℕ) : ℝ)) := by linarith
    have hle_opt : evalPolicy inst π_g (fun _ => 0) ≤ optV inst := by
      unfold optV; exact evalPolicy_le_bellmanV inst π_g (fun _ => 0)
    nlinarith
  have hopt_pos : 0 < optV inst := by linarith
  have hfixed_lt : ∀ M : Finset (Fin n), fixedSampleVal inst M < ε * optV inst := by
    intro M
    have hstop : sampleList inst M.toList (fun ω => stopVal inst (Finset.univ \ M) ω) (fun _ => 0) ≤
        binExpSum M.card p (fun t => ((min t k : ℕ) : ℝ) + (h : ℝ) * p) := by
      simpa [inst] using binInst_sampleList_stopVal_le hk hh p c hp0 hp1 hc0 M
    have hcost_sum : ∑ i ∈ M, (inst.boxes i).cost = (M.card : ℝ) * c := by
      simp [inst, binInst, binBox]
    have hsplit_exp : binExpSum M.card p (fun t => ((min t k : ℕ) : ℝ) + (h : ℝ) * p) =
        (M.card : ℝ) * p - binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) + (h : ℝ) * p := by
      have hfn : ∀ t : ℕ, ((min t k : ℕ) : ℝ) + (h : ℝ) * p =
          ((t : ℝ) - ((t - k : ℕ) : ℝ)) + (h : ℝ) * p := by
        intro t
        have : min t k + (t - k) = t := by omega
        linarith [show ((min t k : ℕ) : ℝ) + ((t - k : ℕ) : ℝ) = (t : ℝ) by exact_mod_cast this]
      have heq1 : binExpSum M.card p (fun t => ((min t k : ℕ) : ℝ) + (h : ℝ) * p) =
          binExpSum M.card p (fun t => ((t : ℝ) - ((t - k : ℕ) : ℝ)) + (h : ℝ) * p) := by
        unfold binExpSum; apply Finset.sum_congr rfl; intro t _; dsimp only; rw [hfn t]
      rw [heq1]
      have hadd : binExpSum M.card p (fun t => ((t : ℝ) - ((t - k : ℕ) : ℝ)) + (h : ℝ) * p) =
          binExpSum M.card p (fun t => (t : ℝ)) -
            binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) +
            binExpSum M.card p (fun _ => (h : ℝ) * p) := by
        unfold binExpSum
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _; ring
      rw [hadd, binExpSum_linear, binExpSum_const]
    have hfs_le : fixedSampleVal inst M ≤
        (h : ℝ) * p + (M.card : ℝ) * p * δ - binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := by
      unfold fixedSampleVal
      rw [hcost_sum]
      have hsimp : (M.card : ℝ) * p - binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) +
          (h : ℝ) * p - (M.card : ℝ) * c =
          (h : ℝ) * p + (M.card : ℝ) * p * δ - binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := by
        dsimp [c]; ring
      linarith
    by_cases hmp : (M.card : ℝ) * p < η
    · have hexp_nonneg : 0 ≤ binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := by
        have h0 := binExpSum_mono M.card hp0 hp1 (fun t _ => Nat.cast_nonneg (t - k))
        rwa [binExpSum_const] at h0
      have hhp_le : (h : ℝ) * p ≤ ((k : ℝ) / s) * δ := by
        have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hh
        have hp_eq : p = δ / s := by
          dsimp [p, δ, n]; rw [Nat.cast_pow, div_div, ← pow_two]
        rw [hp_eq]
        calc (h : ℝ) * (δ / s) ≤ (k : ℝ) * (δ / s) := mul_le_mul_of_nonneg_right hhk (by positivity)
          _ = ((k : ℝ) / s) * δ := by ring
      have hks_lt : (k : ℝ) / s < η := by
        have h2k : (k : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hdiv : ((2 * k + 2 : ℕ) : ℝ) / s < η :=
          (div_lt_iff₀ hs_pos).mpr (by rw [div_lt_iff₀ hη_pos] at hs_eta; linarith)
        calc (k : ℝ) / s ≤ ((2 * k + 2 : ℕ) : ℝ) / s := div_le_div_of_nonneg_right h2k (le_of_lt hs_pos)
          _ < η := hdiv
      have h1 : fixedSampleVal inst M < (2 * η) * δ := by
        have hmp_mul : (M.card : ℝ) * p * δ < η * δ := mul_lt_mul_of_pos_right hmp hδ_pos
        have hlt2 : ((k : ℝ) / s) * δ < η * δ := mul_lt_mul_of_pos_right hks_lt hδ_pos
        linarith
      have h2 : (2 * η) * δ ≤ ε * ((1 / 2 : ℝ) * δ) := by nlinarith [hη_eps, hδ_pos]
      have h3 : ε * ((1 / 2 : ℝ) * δ) ≤ ε * optV inst :=
        mul_le_mul_of_nonneg_left hopt_lb (le_of_lt hε)
      linarith
    · have hmp_ge : η ≤ (M.card : ℝ) * p := le_of_not_gt hmp
      have hm_ge_prod : 2 * (k + 1) ≤ M.card := by
        have hs_sq : ((2 * k + 2 : ℕ) : ℝ) / η ≤ (n : ℝ) := by
          have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have h1 : (s : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; nlinarith
          exact (le_of_lt hs_eta).trans h1
        have hηn : ((2 * k + 2 : ℕ) : ℝ) ≤ η * (n : ℝ) := by
          have h1 := (div_le_iff₀ hη_pos).mp hs_sq
          linarith
        have hmn : η * (n : ℝ) ≤ (M.card : ℝ) := by
          dsimp [p] at hmp_ge
          rw [mul_one_div, le_div_iff₀ hn_pos] at hmp_ge
          linarith
        have hnat : ((2 * k + 2 : ℕ) : ℝ) ≤ (M.card : ℝ) := by linarith
        have hnat' : 2 * k + 2 ≤ M.card := by exact_mod_cast hnat
        omega
      have hk1_mem : k + 1 ∈ Finset.range (M.card + 1) := by
        rw [Finset.mem_range]; omega
      have hterm_ge : (Nat.choose M.card (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (M.card - (k + 1)) ≤
          binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := by
        unfold binExpSum
        have hnonneg : ∀ t ∈ Finset.range (M.card + 1),
            0 ≤ (Nat.choose M.card t : ℝ) * p ^ t * (1 - p) ^ (M.card - t) * ((t - k : ℕ) : ℝ) := by
          intro t _
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
            (pow_nonneg (sub_nonneg.mpr hp1) _)) (Nat.cast_nonneg _)
        have hsingle := Finset.single_le_sum hnonneg hk1_mem
        simpa using hsingle
      have hdesc : ((M.card : ℝ) / 2) ^ (k + 1) ≤ (Nat.descFactorial M.card (k + 1) : ℝ) :=
        descFactorial_ge_half_pow M.card (k + 1) hm_ge_prod
      have hfac_eq : (Nat.descFactorial M.card (k + 1) : ℝ) =
          (Nat.factorial (k + 1) : ℝ) * (Nat.choose M.card (k + 1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M.card (k + 1)
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hch_ge : ((M.card : ℝ) * p / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
          (Nat.choose M.card (k + 1) : ℝ) * p ^ (k + 1) := by
        have hpow_eq : ((M.card : ℝ) * p / 2) ^ (k + 1) = ((M.card : ℝ) / 2) ^ (k + 1) * p ^ (k + 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [hpow_eq, div_le_iff₀ hfac_pos]
        calc ((M.card : ℝ) / 2) ^ (k + 1) * p ^ (k + 1)
            ≤ (Nat.descFactorial M.card (k + 1) : ℝ) * p ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hdesc (pow_nonneg hp0 _)
          _ = (Nat.choose M.card (k + 1) : ℝ) * p ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by
              rw [hfac_eq]; ring
      have hη_pow : (η / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
          ((M.card : ℝ) * p / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (le_of_lt hfac_pos)
      have h1sub_ge : (1 : ℝ) / 4 ≤ (1 - p) ^ (M.card - (k + 1)) := by
        have hM_le_n : M.card - (k + 1) ≤ n := by
          have : M.card ≤ n := by simpa using Finset.card_le_univ M
          omega
        have hpow_mono : (1 - p) ^ n ≤ (1 - p) ^ (M.card - (k + 1)) :=
          pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) hM_le_n
        have hq : (1 : ℝ) / 4 ≤ (1 - p) ^ n := by
          simpa [p] using one_sub_inv_pow_ge_quarter n (by omega)
        exact hq.trans hpow_mono
      have hC₀_le : C₀ ≤ binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := by
        have hnonneg1 : 0 ≤ (η / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by positivity
        calc C₀ = ((η / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (1 / 4 : ℝ) := by
              dsimp [C₀]; ring
          _ ≤ ((Nat.choose M.card (k + 1) : ℝ) * p ^ (k + 1)) * (1 - p) ^ (M.card - (k + 1)) :=
              mul_le_mul (hη_pow.trans hch_ge) h1sub_ge (by positivity) (by positivity)
          _ ≤ binExpSum M.card p (fun t => ((t - k : ℕ) : ℝ)) := hterm_ge
      have htop_lt : (h : ℝ) * p + (M.card : ℝ) * p * δ < C₀ := by
        have hM_le_n : M.card ≤ n := by simpa using Finset.card_le_univ M
        have hmp1 : (M.card : ℝ) * p ≤ 1 := by
          dsimp [p]
          rw [mul_one_div, div_le_one hn_pos]
          exact_mod_cast hM_le_n
        have hhp1 : (h : ℝ) * p ≤ (k : ℝ) * δ := by
          have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hh
          have hps : p ≤ δ := by
            dsimp [p, δ, n]
            apply div_le_div_of_nonneg_left zero_le_one hs_pos
            rw [Nat.cast_pow]
            have : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
            nlinarith
          exact mul_le_mul hhk hps hp0 (Nat.cast_nonneg _)
        have hk1_lt : ((k : ℝ) + 1) * δ < C₀ := by
          have hs_C₀' : ((k : ℝ) + 1) < (s : ℝ) * C₀ := (div_lt_iff₀ hC₀_pos).mp hs_C₀
          have h1 : ((k : ℝ) + 1) / s < C₀ := (div_lt_iff₀ hs_pos).mpr (by linarith)
          have h2 : ((k : ℝ) + 1) * δ = ((k : ℝ) + 1) / s := by dsimp [δ]; ring
          linarith
        have hmpδ : (M.card : ℝ) * p * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hmp1 hδ0
        linarith
      have hneg : fixedSampleVal inst M < 0 := by linarith
      have hrhs : 0 < ε * optV inst := mul_pos hε hopt_pos
      linarith
  refine ⟨n, inst, rfl, rfl, hopt_pos, hfixed_lt, ?_⟩
  intro M π hfs
  have hle := evalPolicy_IsFixedSample_le inst M π (fun _ => 0) hfs
  have h1 : (Finset.univ \ Finset.univ : Finset (Fin n)) ∪ M = M := by
    rw [Finset.sdiff_self, Finset.empty_union]
  have h2 : M ∩ Finset.univ = M := Finset.inter_univ M
  rw [h1, h2] at hle
  have hsim : evalPolicy inst π (fun _ => 0) ≤ fixedSampleVal inst M := hle
  exact lt_of_le_of_lt hsim (hfixed_lt M)

/-! ## 7. Committing Policies (`[1 - 2*e^(-2), 8/9]`) and One-Order (`[1/2, 30/31]`) Bounds -/

theorem O1_ge_half_Vh {n : ℕ} (inst : Instance n) :
    ∃ ord : List (Fin n), ∃ π : Policy n inst.k inst.h Finset.univ,
      IsSingleOrder ord π ∧ (1 / 2 : ℝ) * optV inst ≤ evalPolicy inst π (fun _ => 0) := by
  have hσ := fun i => exists_resVal (inst.boxes i)
  let σ : Fin n → ℝ := fun i => (hσ i).choose
  have hres : ∀ i, (inst.boxes i).HasResVal (σ i) := fun i => (hσ i).choose_spec
  let ord : List (Fin n) :=
    (Finset.univ : Finset (Fin n)).toList.mergeSort (fun a b => decide (σ b ≤ σ a))
  have hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord := by
    dsimp only [ord]
    have hpw := List.pairwise_mergeSort (le := fun a b : Fin n => decide (σ b ≤ σ a))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        by_cases h : σ b ≤ σ a
        · simp [h]
        · have h' : σ a ≤ σ b := le_of_not_ge h; simp [h'])
      (Finset.univ : Finset (Fin n)).toList
    exact hpw.imp (fun {a b} h => of_decide_eq_true h)
  have hord_mem : ∀ i, i ∉ (∅ : Finset (Fin n)) → i ∈ ord := by
    intro i _
    dsimp only [ord]
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    exact Finset.mem_univ i
  let π_open : Policy n inst.k inst.h Finset.univ :=
    weitzmanPolicy inst ∅ (by simp) σ ord Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hπ_open_ord : IsSingleOrder ord π_open :=
    (weitzmanPolicy_isFixedReserve inst ∅ (by simp) σ ord (by simp) Finset.univ
      (Finset.subset_univ _) (fun _ => 0)).2
  have hπ_open_ge : sampleList inst Finset.univ.toList (fun ω =>
      topKSum inst.k (Finset.univ.toList.map fun i => Box.clippedCap (σ i) (ω i))) (fun _ => 0) ≤
      evalPolicy inst π_open (fun _ => 0) := by
    have hge := weitzmanPolicy_ge_sampleList inst ∅ (by simp) σ hres ord hord_pw hord_mem
      Finset.univ (Finset.subset_univ _) (fun _ => 0)
    simpa [π_open, Finset.sdiff_self, Finset.toList_empty] using hge
  let B_h : Finset (Fin n) := ((sortedMeanIdx inst).take inst.h).toFinset
  have hBh_card : B_h.card ≤ inst.h :=
    (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have hnodup_Bh : ((sortedMeanIdx inst).take inst.h).Nodup :=
    ((sortedMeanIdx_perm inst).nodup_iff.mpr (Finset.nodup_toList _)).sublist (List.take_sublist _ _)
  have hBh_sum : ∑ j ∈ B_h, (inst.boxes j).mean = topMeanSum inst inst.h := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList B_h.val]
    simp only [Multiset.map_coe, Multiset.sum_coe]
    exact ((List.toFinset_toList hnodup_Bh).map _).sum_eq
  let π_closed : Policy n inst.k inst.h Finset.univ :=
    .stop ∅ B_h (by simp) (Finset.subset_univ _) hBh_card (by simpa using hBh_card.trans inst.hh)
  have hπ_closed_ord : IsSingleOrder ord π_closed := trivial
  have hπ_closed_eq : evalPolicy inst π_closed (fun _ => 0) = topMeanSum inst inst.h := by
    simp [evalPolicy, π_closed, hBh_sum]
  obtain ⟨π_opt, hπ_opt⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
  have hopt_cap : optV inst ≤
      sampleList inst Finset.univ.toList (fun ω =>
        let p := runPolicy π_opt ω
        ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) (fun _ => 0) := by
    unfold optV
    rw [← hπ_opt, ← evalCapped_eq_sampleList inst σ π_opt (fun _ => 0)]
    exact evalPolicy_le_evalCapped inst σ hres π_opt
  have hpt : ∀ ω : Fin n → ℝ,
      (let p := runPolicy π_opt ω
       ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) ≤
      topKSum inst.k (Finset.univ.toList.map fun i => Box.clippedCap (σ i) (ω i)) +
        topMeanSum inst inst.h := by
    intro ω
    let p := runPolicy π_opt ω
    have hp := runPolicy_spec π_opt ω
    have h1 : ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) ≤
        topKSum inst.k (Finset.univ.toList.map fun i => Box.clippedCap (σ i) (ω i)) := by
      have hp1_k : p.1.card ≤ inst.k := by have := hp.2.2.2; dsimp [p] at *; omega
      have hsub := topKSum_R_union_ge inst.k ∅ p.1 ∅ (by simp) (by simp)
        (by simpa using hp1_k)
        (fun i => Box.clippedCap (σ i) (ω i)) (fun j => (inst.boxes j).mean)
      simpa using hsub
    have h2 : ∑ j ∈ p.2, (inst.boxes j).mean ≤ topMeanSum inst inst.h := by
      have hnodup_all : (sortedMeanIdx inst).Nodup :=
        (sortedMeanIdx_perm inst).nodup_iff.mpr (Finset.nodup_toList _)
      let ordSc := (sortedMeanIdx inst).filter (fun j => decide (j ∈ p.2))
      have hnodup_ordSc : ordSc.Nodup := hnodup_all.filter _
      have hperm_Sc : ordSc.Perm p.2.toList := by
        rw [List.perm_ext_iff_of_nodup hnodup_ordSc (Finset.nodup_toList _)]
        intro x; simp [ordSc, (sortedMeanIdx_perm inst).mem_iff]
      have hord_len : ordSc.length ≤ inst.h := by
        rw [hperm_Sc.length_eq, Finset.length_toList]; exact hp.2.2.1
      have hfin_sum : ∑ j ∈ p.2, (inst.boxes j).mean =
          (p.2.toList.map fun j => (inst.boxes j).mean).sum := by
        rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList p.2.val]; simp [Finset.toList]
      have heq1 : ∑ j ∈ p.2, (inst.boxes j).mean =
          (((ordSc.drop 0).take inst.h).map fun j => (inst.boxes j).mean).sum := by
        rw [hfin_sum, List.drop_zero, List.take_of_length_le hord_len]
        exact (hperm_Sc.map _).sum_eq.symm
      have heq2 : topMeanSum inst inst.h =
          ((((sortedMeanIdx inst).drop 0).take inst.h).map fun j => (inst.boxes j).mean).sum := by
        simp [topMeanSum, List.drop_zero]
      rw [heq1, heq2]
      exact sublist_drop_take_sum_le (fun i => (inst.boxes i).mean)
        (fun i => (inst.boxes i).mean_nonneg)
        (List.filter_sublist : List.Sublist ordSc (sortedMeanIdx inst))
        (sortedMeanIdx_pairwise inst) 0 inst.h
    linarith
  have hsum_ge : optV inst ≤
      evalPolicy inst π_open (fun _ => 0) + evalPolicy inst π_closed (fun _ => 0) := by
    have hmono := sampleList_mono inst Finset.univ.toList hpt (fun _ => 0)
    rw [sampleList_add, sampleList_add, sampleList_const] at hmono
    rw [sampleList_add] at hopt_cap
    linarith
  by_cases hcmp : evalPolicy inst π_closed (fun _ => 0) ≤ evalPolicy inst π_open (fun _ => 0)
  · exact ⟨ord, π_open, hπ_open_ord, by linarith⟩
  · exact ⟨ord, π_closed, hπ_closed_ord, by linarith⟩

theorem topKSum_split_union_full {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (U R : Finset (Fin n)) (obs : Fin n → ℝ) :
    ∃ S_open S_closed : Finset (Fin n),
      S_open ⊆ Finset.univ \ (U ∪ R) ∧ S_closed ⊆ R ∧
      S_closed.card ≤ inst.h ∧ S_open.card + S_closed.card ≤ inst.k ∧
      topKSum inst.k
        ((Finset.univ \ (U ∪ R)).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean) =
        ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean := by
  let L1 := (Finset.univ \ (U ∪ R)).toList
  let L2 := R.toList
  let O := L1.map obs
  let C := L2.map fun j => (inst.boxes j).mean
  obtain ⟨T, hTk, hTeq⟩ := topKSum_attained inst.k (O ++ C)
  let S_open : Finset (Fin n) :=
    (Finset.univ.filter fun i : Fin O.length => inlApp O C i ∈ T).image
      (fun i => L1[i.1]'(by simpa [O] using i.2))
  let S_closed : Finset (Fin n) :=
    (Finset.univ.filter fun j : Fin C.length => inrApp O C j ∈ T).image
      (fun j => L2[j.1]'(by simpa [C] using j.2))
  have ho : S_open ⊆ Finset.univ \ (U ∪ R) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hc_sub_R : S_closed ⊆ R := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have ht : S_open.card + S_closed.card ≤ inst.k := by
    let TO := T.filter (fun x : Fin (O ++ C).length => x.1 < O.length)
    let TC := T.filter (fun x : Fin (O ++ C).length => ¬ x.1 < O.length)
    have hO_le : S_open.card ≤ TO.card := by
      calc S_open.card ≤ (Finset.univ.filter fun i : Fin O.length => inlApp O C i ∈ T).card :=
            Finset.card_image_le
        _ = TO.card := by
            apply Finset.card_bij (fun i _ => inlApp O C i)
            · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
            · intro a _ b _ h; exact inlApp_inj O C h
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
              refine ⟨⟨x.1, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
              convert hxT; ext; rfl
    have hC_le : S_closed.card ≤ TC.card := by
      calc S_closed.card ≤ (Finset.univ.filter fun j : Fin C.length => inrApp O C j ∈ T).card :=
            Finset.card_image_le
        _ = TC.card := by
            apply Finset.card_bij (fun j _ => inrApp O C j)
            · intro j hj; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by dsimp [inrApp]; omega⟩
            · intro a _ b _ h; exact inrApp_inj O C h
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxT, _⟩
              have hxlen : x.1 < O.length + C.length := by simpa [List.length_append] using x.2
              refine ⟨⟨x.1 - O.length, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · convert hxT; ext; dsimp [inrApp]; omega
              · ext; dsimp [inrApp]; omega
    have hsum_card : TO.card + TC.card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)
    omega
  have hch : S_closed.card ≤ inst.h := by omega
  have hnodup1 : L1.Nodup := Finset.nodup_toList _
  have hnodup2 : L2.Nodup := Finset.nodup_toList _
  have hinj1 : Function.Injective (fun i : Fin O.length => L1[i.1]'(by simpa [O] using i.2)) :=
    fun _ _ hab => Fin.ext (hnodup1.getElem_inj_iff.mp hab)
  have hinj2 : Function.Injective (fun j : Fin C.length => L2[j.1]'(by simpa [C] using j.2)) :=
    fun _ _ hab => Fin.ext (hnodup2.getElem_inj_iff.mp hab)
  have hsum_eq : ∑ i ∈ T, (O ++ C)[i] = ∑ i ∈ S_open, obs i + ∑ j ∈ S_closed, (inst.boxes j).mean := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun x : Fin (O ++ C).length => x.1 < O.length)]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ hab => hinj1 hab)]
      apply Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        convert (Finset.mem_filter.mp hx).1; ext; rfl
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; refine ⟨inlApp O C i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩, Fin.ext rfl⟩
      · intro x hx
        have hxlt := (Finset.mem_filter.mp hx).2
        have h1 : (O ++ C)[x.1] = O[x.1]'hxlt := List.getElem_append_left hxlt
        change (O ++ C)[x.1] = obs (L1[x.1]'(by simpa [O] using hxlt))
        rw [h1]; simp [O]
    · rw [Finset.sum_image (fun a _ b _ hab => hinj2 hab)]
      apply Finset.sum_bij (fun x hx =>
        ⟨x.1 - O.length, by
          have hxlen : x.1 < O.length + C.length := by rw [← List.length_append]; exact x.2
          have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
          omega⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        convert (Finset.mem_filter.mp hx).1; ext; dsimp [inrApp]; omega
      · intro a ha b hb h
        have ha_ge := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
        have hb_ge := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
        have hv : a.1 - O.length = b.1 - O.length := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hlen : O.length + j.1 < (O ++ C).length := by rw [List.length_append]; omega
        refine ⟨⟨O.length + j.1, hlen⟩,
          Finset.mem_filter.mpr ⟨by simpa [inrApp] using (Finset.mem_filter.mp hj).2, by dsimp; omega⟩,
          Fin.ext (by simp)⟩
      · intro x hx
        have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        have hlen : x.1 < O.length + C.length := by rw [← List.length_append]; exact x.2
        have h1 : (O ++ C)[x.1] = C[x.1 - O.length]'(by omega) := List.getElem_append_right hge
        have hlen2 : x.1 - O.length < L2.length := by
          have : x.1 - O.length < C.length := by omega
          simpa [C] using this
        change (O ++ C)[x.1] = (inst.boxes (L2[x.1 - O.length]'hlen2)).mean
        rw [h1]; simp [C]
  exact ⟨S_open, S_closed, ho, hc_sub_R, hch, ht, hTeq.trans hsum_eq⟩

def weitzmanCommitStopPol {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (I U_full : Finset (Fin n)) (hCI_sub : (Finset.univ \ I) ⊆ U_full) (obs : Fin n → ℝ) :
    Policy n inst.k inst.h U_full :=
  let R := Finset.univ \ I
  let h := topKSum_split_union_full inst hhk (U_full \ R) R obs
  let So := h.choose
  let Sc := h.choose_spec.choose
  let spec := h.choose_spec.choose_spec
  .stop So Sc (by rw [← Finset.sdiff_union_of_subset hCI_sub]; exact spec.1)
    (spec.2.1.trans hCI_sub) spec.2.2.1 spec.2.2.2.1

theorem evalPolicy_weitzmanCommitStopPol {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (I U_full : Finset (Fin n)) (hCI_sub : (Finset.univ \ I) ⊆ U_full) (obs : Fin n → ℝ) :
    evalPolicy inst (weitzmanCommitStopPol inst hhk I U_full hCI_sub obs) obs =
      topKSum inst.k
        ((Finset.univ \ U_full).toList.map obs ++
          (Finset.univ \ I).toList.map fun j => (inst.boxes j).mean) := by
  simp only [weitzmanCommitStopPol, evalPolicy]
  have heq := (topKSum_split_union_full inst hhk (U_full \ (Finset.univ \ I)) (Finset.univ \ I) obs).choose_spec.choose_spec.2.2.2.2
  rw [← heq, Finset.sdiff_union_of_subset hCI_sub]

/-- Explicit committing Weitzman policy when `h = k`: never opens boxes outside `I` and reserves `univ \ I` closed-only. -/
def weitzmanCommitPolicy {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (I : Finset (Fin n)) (σ : Fin n → ℝ) (ord : List (Fin n))
    (U_full : Finset (Fin n)) (hCI_sub : (Finset.univ \ I) ⊆ U_full) (obs : Fin n → ℝ) :
    Policy n inst.k inst.h U_full :=
  let stopPol := weitzmanCommitStopPol inst hhk I U_full hCI_sub obs
  match firstLive ord (U_full \ (Finset.univ \ I)) with
  | none => stopPol
  | some i =>
      if hi : i ∈ U_full \ (Finset.univ \ I) then
        let O := (Finset.univ \ U_full).toList.map obs ++
          (Finset.univ \ I).toList.map fun j => (inst.boxes j).mean
        if 0 < σ i ∧ (O.filter fun x => decide (σ i < x)).length < inst.k then
          have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ (Finset.univ \ I) := (Finset.mem_sdiff.mp hi).2
          have hCI_sub' : (Finset.univ \ I) ⊆ U_full.erase i :=
            Finset.subset_erase.mpr ⟨hCI_sub, hi_not_R⟩
          .inspect i hi_full fun v =>
            weitzmanCommitPolicy inst hhk I σ ord (U_full.erase i) hCI_sub' (Function.update obs i v)
        else stopPol
      else stopPol
termination_by U_full.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hi_full

theorem weitzmanCommitPolicy_isCommitting_and_singleOrder {n : ℕ} (inst : Instance n)
    (hhk : inst.h = inst.k) (I : Finset (Fin n)) (σ : Fin n → ℝ) (ord : List (Fin n))
    (hord : ∀ j ∈ Finset.univ \ I, j ∉ ord)
    (U_full : Finset (Fin n)) (hCI_sub : (Finset.univ \ I) ⊆ U_full) (obs : Fin n → ℝ) :
    IsCommitting I (weitzmanCommitPolicy inst hhk I σ ord U_full hCI_sub obs) ∧
    IsSingleOrder ord (weitzmanCommitPolicy inst hhk I σ ord U_full hCI_sub obs) := by
  induction hcard : U_full.card using Nat.strong_induction_on generalizing U_full obs with
  | ind m ih =>
    unfold weitzmanCommitPolicy
    have hSc_comm : (topKSum_split_union_full inst hhk (U_full \ (Finset.univ \ I)) (Finset.univ \ I) obs).choose_spec.choose ⊆
        Finset.univ \ I :=
      (topKSum_split_union_full inst hhk _ _ obs).choose_spec.choose_spec.2.1
    cases hfl : firstLive ord (U_full \ (Finset.univ \ I)) with
    | none =>
        dsimp only [weitzmanCommitStopPol, IsCommitting, IsSingleOrder]
        exact ⟨hSc_comm, trivial⟩
    | some i =>
        dsimp only
        have hi : i ∈ U_full \ (Finset.univ \ I) := firstLive_mem hfl
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        split_ifs with hcond
        · have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ (Finset.univ \ I) := (Finset.mem_sdiff.mp hi).2
          have hi_I : i ∈ I := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi_not_R; exact hi_not_R
          have hCI_sub' : (Finset.univ \ I) ⊆ U_full.erase i :=
            Finset.subset_erase.mpr ⟨hCI_sub, hi_not_R⟩
          have hlt : (U_full.erase i).card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hi_full
          have hcont := fun v => ih (U_full.erase i).card hlt (U_full.erase i) hCI_sub' (Function.update obs i v) rfl
          have hfl_full : firstLive ord U_full = some i := by
            rw [← firstLive_sdiff_eq ord U_full (Finset.univ \ I) hord]; exact hfl
          exact ⟨⟨hi_I, fun v => (hcont v).1⟩, ⟨hfl_full, fun v => (hcont v).2⟩⟩
        · dsimp only [weitzmanCommitStopPol, IsCommitting, IsSingleOrder]
          exact ⟨hSc_comm, trivial⟩

theorem weitzmanCommitPolicy_ge_sampleList {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (I : Finset (Fin n)) (σ : Fin n → ℝ) (hres : ∀ i, (inst.boxes i).HasResVal (σ i))
    (ord : List (Fin n))
    (hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord)
    (hord_mem : ∀ i ∈ I, i ∈ ord)
    (U_full : Finset (Fin n)) (hCI_sub : (Finset.univ \ I) ⊆ U_full) (obs : Fin n → ℝ) :
    sampleList inst (U_full ∩ I).toList (fun ω =>
      topKSum inst.k
        (((Finset.univ \ U_full).toList.map obs ++
            (Finset.univ \ I).toList.map fun j => (inst.boxes j).mean) ++
          ((U_full ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs ≤
      evalPolicy inst (weitzmanCommitPolicy inst hhk I σ ord U_full hCI_sub obs) obs := by
  have hUI_eq : ∀ V : Finset (Fin n), V \ (Finset.univ \ I) = V ∩ I := by
    intro V; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and, not_not]
  induction hcard : U_full.card using Nat.strong_induction_on generalizing U_full obs with
  | ind m ih =>
    let R := Finset.univ \ I
    let O := (Finset.univ \ U_full).toList.map obs ++ R.toList.map fun j => (inst.boxes j).mean
    have hstop_eq : evalPolicy inst (weitzmanCommitStopPol inst hhk I U_full hCI_sub obs) obs = topKSum inst.k O :=
      evalPolicy_weitzmanCommitStopPol inst hhk I U_full hCI_sub obs
    have hstop_case : (∀ ω : Fin n → ℝ,
        topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i))) ≤
          topKSum inst.k O) →
        sampleList inst (U_full ∩ I).toList (fun ω =>
          topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs ≤
          topKSum inst.k O := by
      intro hpt
      calc sampleList inst (U_full ∩ I).toList (fun ω =>
            topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i)))) obs
          ≤ sampleList inst (U_full ∩ I).toList (fun _ => topKSum inst.k O) obs :=
            sampleList_mono inst (U_full ∩ I).toList hpt obs
        _ = topKSum inst.k O := sampleList_const inst (U_full ∩ I).toList _ obs
    have hfirst_none : firstLive ord (U_full \ (Finset.univ \ I)) = none → U_full ∩ I = ∅ := by
      intro hnone
      rw [← hUI_eq]
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxI : x ∈ I := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hx; exact hx.2
      have hnone' := List.find?_eq_none.mp hnone x (hord_mem x hxI)
      simp only [decide_eq_true_eq] at hnone'
      exact hnone' hx
    have hfirst_max : ∀ i, firstLive ord (U_full \ (Finset.univ \ I)) = some i → ∀ j ∈ U_full ∩ I, σ j ≤ σ i := by
      intro i hfl j hj
      rw [← hUI_eq] at hj
      exact firstLive_max_resVal σ ord hord_pw (U_full \ (Finset.univ \ I))
        (fun x hx => hord_mem x ((hUI_eq U_full ▸ hx |> Finset.mem_inter.mp).2)) hfl j hj
    unfold weitzmanCommitPolicy
    cases hfl : firstLive ord (U_full \ (Finset.univ \ I)) with
    | none =>
        dsimp only
        have hUe : U_full ∩ I = ∅ := hfirst_none hfl
        have hUlist : (U_full ∩ I).toList = [] := by simp [hUe]
        rw [hUlist]
        simp only [sampleList, List.map_nil, List.append_nil]
        exact le_of_eq hstop_eq.symm
    | some i =>
        dsimp only
        have hi : i ∈ U_full \ (Finset.univ \ I) := firstLive_mem hfl
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        have hmax_i := hfirst_max i hfl
        split_ifs with hcond
        · have hi_full : i ∈ U_full := (Finset.mem_sdiff.mp hi).1
          have hi_not_R : i ∉ R := (Finset.mem_sdiff.mp hi).2
          have hi_inter : i ∈ U_full ∩ I := by rw [← hUI_eq]; exact hi
          have hCI_sub' : R ⊆ U_full.erase i := Finset.subset_erase.mpr ⟨hCI_sub, hi_not_R⟩
          have hlt : (U_full.erase i).card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hi_full
          have hU_erase : U_full.erase i ∩ I = (U_full ∩ I).erase i := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          have hperm_U : (U_full ∩ I).toList.Perm (i :: ((U_full ∩ I).erase i).toList) := by
            rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
              (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)]
            intro x
            simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
            by_cases hxi : x = i
            · subst hxi; simp [hi_inter]
            · simp [hxi]
          rw [sampleList_perm inst hperm_U (Finset.nodup_toList _)]
          simp only [sampleList, evalPolicy]
          have hcost : (inst.boxes i).cost =
              ((inst.boxes i).support.map fun pv => pv.1 * max (pv.2 - σ i) 0).sum :=
            (hres i).symm
          have hstep : ∀ pv ∈ (inst.boxes i).support,
              sampleList inst ((U_full ∩ I).erase i).toList (fun ω =>
                topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (Function.update obs i pv.2) ≤
              evalPolicy inst
                (weitzmanCommitPolicy inst hhk I σ ord (U_full.erase i) hCI_sub' (Function.update obs i pv.2))
                (Function.update obs i pv.2) - max (pv.2 - σ i) 0 := by
            intro pv hpv
            have hih := ih (U_full.erase i).card hlt (U_full.erase i) hCI_sub' (Function.update obs i pv.2) rfl
            rw [hU_erase] at hih
            have hO_perm : ((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2)).Perm
                (pv.2 :: (Finset.univ \ U_full).toList.map obs) := by
              have hset : (Finset.univ \ U_full.erase i).toList.Perm (i :: (Finset.univ \ U_full).toList) := by
                rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
                  (List.nodup_cons.mpr ⟨by simp [hi_full], Finset.nodup_toList _⟩)]
                intro x
                simp only [Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
                  List.mem_cons, true_and, not_and]
                by_cases hxi : x = i
                · subst hxi; simp [hi_full]
                · simp [hxi]
              refine (hset.map _).trans ?_
              simp only [List.map_cons, Function.update_self]
              apply List.Perm.cons
              have hcongr : (Finset.univ \ U_full).toList.map (Function.update obs i pv.2) =
                  (Finset.univ \ U_full).toList.map obs := by
                apply List.map_congr_left
                intro x hx
                have hxi : x ≠ i := fun h => by
                  subst h; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 hi_full
                rw [Function.update_of_ne hxi]
              rw [hcongr]
            have hstep_pt : ∀ ω : Fin n → ℝ,
                (∀ j ∉ ((U_full ∩ I).erase i).toList, ω j = Function.update obs i pv.2 j) →
                topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun j => Box.clippedCap (σ j) (ω j))) =
                  topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                    max (pv.2 - σ i) 0 := by
              intro ω hω
              have hωi : ω i = pv.2 := by simpa using hω i (by simp)
              let O_obs := (Finset.univ \ U_full).toList.map obs
              let R_means := R.toList.map fun j => (inst.boxes j).mean
              let U_er := ((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j)
              have hperm1 : (O ++ ((U_full ∩ I).toList.map fun j => Box.clippedCap (σ j) (ω j))).Perm
                  (Box.clippedCap (σ i) pv.2 :: (O_obs ++ R_means ++ U_er)) := by
                have hpU := hperm_U.map (fun j => Box.clippedCap (σ j) (ω j))
                simp only [List.map_cons, hωi] at hpU
                have h1 : (O ++ ((U_full ∩ I).toList.map fun j => Box.clippedCap (σ j) (ω j))).Perm
                    (O ++ (Box.clippedCap (σ i) pv.2 :: U_er)) := List.Perm.append_left O hpU
                refine h1.trans ?_
                have h2 : O ++ (Box.clippedCap (σ i) pv.2 :: U_er) =
                    (O_obs ++ R_means) ++ (Box.clippedCap (σ i) pv.2 :: U_er) := rfl
                rw [h2]
                simpa [List.append_assoc] using
                  (List.perm_middle : ((O_obs ++ R_means) ++ Box.clippedCap (σ i) pv.2 :: U_er).Perm
                    (Box.clippedCap (σ i) pv.2 :: ((O_obs ++ R_means) ++ U_er)))
              have hperm2 : (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R_means) ++ U_er).Perm
                  (pv.2 :: (O_obs ++ R_means ++ U_er)) := by
                have h1 := List.Perm.append_right (R_means ++ U_er) hO_perm
                simpa [O_obs, R_means, U_er, List.append_assoc] using h1
              rw [topKSum_perm hperm1, topKSum_perm hperm2]
              have hcnt : ((O_obs ++ R_means ++ U_er).filter fun x => decide (σ i < x)).length < inst.k := by
                have hU_zero : (U_er.filter fun x => decide (σ i < x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
                  have hjU : j ∈ U_full ∩ I := Finset.mem_of_mem_erase (Finset.mem_toList.mp hj)
                  have hle_i : Box.clippedCap (σ j) (ω j) ≤ σ i := by
                    unfold Box.clippedCap
                    exact max_le (le_of_lt hcond.1) ((min_le_right _ _).trans (hmax_i j hjU))
                  simp [not_lt.mpr hle_i]
                have hsplit_f : O_obs ++ R_means ++ U_er = O ++ U_er := rfl
                rw [hsplit_f, List.filter_append, List.length_append, hU_zero, List.length_nil, add_zero]
                exact hcond.2
              exact (topKSum_weitzman_step inst.k (σ i) pv.2 (le_of_lt hcond.1)
                ((inst.boxes i).prize_nonneg pv hpv) _ hcnt).symm
            have hcongr_s := sampleList_congr_eq_on inst ((U_full ∩ I).erase i).toList _ _
              (Function.update obs i pv.2) hstep_pt
            rw [hcongr_s]
            have hsub_s : sampleList inst ((U_full ∩ I).erase i).toList (fun ω : Fin n → ℝ =>
                topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                  max (pv.2 - σ i) 0) (Function.update obs i pv.2) =
                sampleList inst ((U_full ∩ I).erase i).toList (fun ω : Fin n → ℝ =>
                  topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                  (Function.update obs i pv.2) - max (pv.2 - σ i) 0 := by
              have hadd_f := sampleList_add inst ((U_full ∩ I).erase i).toList
                (fun ω => topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (fun _ => -max (pv.2 - σ i) 0) (Function.update obs i pv.2)
              have hconst_f := sampleList_const inst ((U_full ∩ I).erase i).toList (-max (pv.2 - σ i) 0)
                (Function.update obs i pv.2)
              have hsub_fn : (fun ω : Fin n → ℝ => topKSum inst.k
                  (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                    R.toList.map fun j => (inst.boxes j).mean) ++
                    (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) -
                  max (pv.2 - σ i) 0) =
                  (fun ω : Fin n → ℝ => topKSum inst.k
                    (((Finset.univ \ U_full.erase i).toList.map (Function.update obs i pv.2) ++
                      R.toList.map fun j => (inst.boxes j).mean) ++
                      (((U_full ∩ I).erase i).toList.map fun j => Box.clippedCap (σ j) (ω j))) +
                    (-max (pv.2 - σ i) 0)) := by
                ext ω; ring
              rw [hsub_fn, hadd_f, hconst_f]; ring
            rw [hsub_s]
            linarith
          have hsum_le : ((inst.boxes i).support.map fun pv =>
              pv.1 * sampleList inst ((U_full ∩ I).erase i).toList (fun ω =>
                topKSum inst.k (O ++ ((U_full ∩ I).toList.map fun j => Box.clippedCap (σ j) (ω j))))
                (Function.update obs i pv.2)).sum ≤
              ((inst.boxes i).support.map fun pv =>
                pv.1 * (evalPolicy inst
                  (weitzmanCommitPolicy inst hhk I σ ord (U_full.erase i) hCI_sub' (Function.update obs i pv.2))
                  (Function.update obs i pv.2) - max (pv.2 - σ i) 0)).sum :=
            list_sum_map_le _ fun pv hpv => mul_le_mul_of_nonneg_left (hstep pv hpv)
              ((inst.boxes i).prob_nonneg pv hpv)
          have hsplit_rhs : ((inst.boxes i).support.map fun pv =>
              pv.1 * (evalPolicy inst
                (weitzmanCommitPolicy inst hhk I σ ord (U_full.erase i) hCI_sub' (Function.update obs i pv.2))
                (Function.update obs i pv.2) - max (pv.2 - σ i) 0)).sum =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * evalPolicy inst
                  (weitzmanCommitPolicy inst hhk I σ ord (U_full.erase i) hCI_sub' (Function.update obs i pv.2))
                  (Function.update obs i pv.2)).sum - (inst.boxes i).cost := by
            rw [hcost]
            induction (inst.boxes i).support with
            | nil => simp
            | cons a t iht => simp only [List.map_cons, List.sum_cons] at iht ⊢; linarith
          linarith
        · rw [hstop_eq]
          apply hstop_case
          intro ω
          by_cases hσ0 : σ i ≤ 0
          · apply topKSum_append_le_of_nonpos
            intro x hx
            rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hjU : j ∈ U_full ∩ I := Finset.mem_toList.mp hj
            have hle0 : σ j ≤ 0 := (hmax_i j hjU).trans hσ0
            unfold Box.clippedCap
            exact max_le le_rfl ((min_le_right _ _).trans hle0)
          · have hσ_pos : 0 < σ i := lt_of_not_ge hσ0
            have hO_ge : inst.k ≤ (O.filter fun x => decide (σ i < x)).length := by
              by_contra hlt
              exact hcond ⟨hσ_pos, lt_of_not_ge hlt⟩
            apply topKSum_append_le_of_many_gt (σ i) O _ hO_ge
            intro x hx
            rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hjU : j ∈ U_full ∩ I := Finset.mem_toList.mp hj
            unfold Box.clippedCap
            exact max_le (le_of_lt hσ_pos) ((min_le_right _ _).trans (hmax_i j hjU))

/-- When `h = k`, any committing policy can be upgraded to a single-order `O_1` policy (`IsSingleOrder`). -/
theorem committing_le_O1 {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (I : Finset (Fin n)) (π : Policy n inst.k inst.h Finset.univ) (hcomm : IsCommitting I π) :
    ∃ ord : List (Fin n), ∃ π' : Policy n inst.k inst.h Finset.univ,
      IsSingleOrder ord π' ∧ evalPolicy inst π (fun _ => 0) ≤ evalPolicy inst π' (fun _ => 0) := by
  have hσ := fun i => exists_resVal (inst.boxes i)
  let σ : Fin n → ℝ := fun i => (hσ i).choose
  have hres : ∀ i, (inst.boxes i).HasResVal (σ i) := fun i => (hσ i).choose_spec
  let ord := (I.toList.mergeSort (fun a b => decide (σ b ≤ σ a)))
  have hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord := by
    dsimp only [ord]
    have hpw := List.pairwise_mergeSort (le := fun a b : Fin n => decide (σ b ≤ σ a))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        by_cases h : σ b ≤ σ a
        · simp [h]
        · have h' : σ a ≤ σ b := le_of_not_ge h; simp [h'])
      I.toList
    exact hpw.imp (fun {a b} h => of_decide_eq_true h)
  have hord_not : ∀ j ∈ Finset.univ \ I, j ∉ ord := by
    intro j hj hmem
    dsimp only [ord] at hmem
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hmem
    exact (Finset.mem_sdiff.mp hj).2 hmem
  have hord_mem : ∀ i ∈ I, i ∈ ord := by
    intro i hi
    dsimp only [ord]
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    exact hi
  let π' := weitzmanCommitPolicy inst hhk I σ ord Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hπ'_spec := weitzmanCommitPolicy_isCommitting_and_singleOrder inst hhk I σ ord hord_not
    Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hle_cap : evalPolicy inst π (fun _ => 0) ≤ evalCapped inst σ π (fun _ => 0) :=
    evalPolicy_le_evalCapped inst σ hres π
  rw [evalCapped_eq_sampleList] at hle_cap
  have hrun_open : ∀ {U : Finset (Fin n)} (π₀ : Policy n inst.k inst.h U),
      IsCommitting I π₀ → Finset.univ \ U ⊆ I → ∀ ω, (runPolicy π₀ ω).1 ⊆ I := by
    intro U π₀ hc₀ hU ω
    induction π₀ with
    | stop So _ ho _ _ _ => exact ho.trans hU
    | inspect i _ cont ih =>
        apply ih (ω i) (hc₀.2 (ω i))
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and, not_and] at hx
        by_cases hxi : x = i
        · subst hxi; exact hc₀.1
        · exact hU (by simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact fun hxu => hx hxi hxu)
  have hrun_open_all : ∀ ω, (runPolicy π ω).1 ⊆ I :=
    hrun_open π hcomm (by simp)
  have hrun_closed : ∀ ω : Fin n → ℝ, (runPolicy π ω).2 ⊆ Finset.univ \ I :=
    runPolicy_isCommitting I π hcomm
  have hpt : ∀ ω : Fin n → ℝ,
      (let p := runPolicy π ω
       ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) ≤
      topKSum inst.k
        ((Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) ++
          I.toList.map fun i => Box.clippedCap (σ i) (ω i)) := by
    intro ω
    let p := runPolicy π ω
    have hp := runPolicy_spec π ω
    have hO : p.1 ⊆ Finset.univ \ (Finset.univ \ I) := by
      intro x hx; simp [hrun_open_all ω hx]
    have hsub := topKSum_R_union_ge inst.k (Finset.univ \ I) p.1 p.2 hO (hrun_closed ω)
      hp.2.2.2 (fun i => Box.clippedCap (σ i) (ω i)) (fun j => (inst.boxes j).mean)
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)] using hsub
  have hπ'_ge : sampleList inst (Finset.univ ∩ I).toList (fun ω =>
      topKSum inst.k
        (((Finset.univ \ Finset.univ).toList.map (fun _ => (0 : ℝ)) ++
            (Finset.univ \ I).toList.map fun j => (inst.boxes j).mean) ++
          ((Finset.univ ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i)))) (fun _ => 0) ≤
      evalPolicy inst π' (fun _ => 0) :=
    weitzmanCommitPolicy_ge_sampleList inst hhk I σ hres ord hord_pw hord_mem
      Finset.univ (Finset.subset_univ _) (fun _ => 0)
  let g_I : (Fin n → ℝ) → ℝ := fun ω =>
    topKSum inst.k
      ((Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) ++
        I.toList.map fun i => Box.clippedCap (σ i) (ω i))
  have hsample_append_unused : ∀ (L₁ L₂ : List (Fin n)) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ),
      (∀ j ∈ L₂, ∀ ω v, f (Function.update ω j v) = f ω) →
      sampleList inst (L₁ ++ L₂) f obs = sampleList inst L₁ f obs := by
    intro L₁ L₂ f obs hun
    induction L₁ generalizing obs with
    | nil => simp only [List.nil_append, sampleList]; exact sampleList_congr_unused inst L₂ f obs hun
    | cons i rest ih =>
        simp only [List.cons_append, sampleList]; congr 1
        apply List.map_congr_left; intro pv _; rw [ih]
  have hperm_univ : (Finset.univ : Finset (Fin n)).toList.Perm
      (I.toList ++ (Finset.univ \ I).toList) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun x hx1 y hx2 hxy => by
          subst hxy; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx2)).2 (Finset.mem_toList.mp hx1)⟩)]
    intro x
    simp only [Finset.mem_toList, List.mem_append, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hunused : ∀ j ∈ (Finset.univ \ I).toList, ∀ ω v, g_I (Function.update ω j v) = g_I ω := by
    intro j hj ω v
    have hjC : j ∉ I := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2
    dsimp [g_I]
    congr 2
    apply List.map_congr_left
    intro i hi
    have hij : i ≠ j := fun h => hjC (h ▸ Finset.mem_toList.mp hi)
    rw [Function.update_of_ne hij]
  have hI_eq : sampleList inst I.toList g_I (fun _ => 0) = sampleList inst Finset.univ.toList g_I (fun _ => 0) := by
    rw [sampleList_perm inst hperm_univ (Finset.nodup_toList _), hsample_append_unused _ _ _ _ hunused]
  have hπ'_sim : sampleList inst I.toList g_I (fun _ => 0) ≤ evalPolicy inst π' (fun _ => 0) := by
    simpa [g_I, Finset.sdiff_self, Finset.toList_empty, Finset.univ_inter] using hπ'_ge
  have hmono := sampleList_mono inst Finset.univ.toList hpt (fun _ => 0)
  rw [← hI_eq] at hmono
  exact ⟨ord, π', hπ'_spec.2, hle_cap.trans (hmono.trans hπ'_sim)⟩

/-- Exact 2-selection correlation gap: for `0 ≤ y_i ≤ 1` and `S = ∑ y_i ≤ 2`,
`2 - 2 ∏ (1 - y_i) - ∑ y_i ∏_{j ≠ i} (1 - y_j) ≥ (1 - 2 * exp (-2)) * S`. -/
theorem correlation_gap_two (n : ℕ) (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hS : ∑ i, y i ≤ 2) :
    (1 - 2 * Real.exp (-2)) * (∑ i, y i) ≤
      2 - 2 * (∏ i, (1 - y i)) - ∑ i, y i * (∏ j ∈ Finset.univ.erase i, (1 - y j)) := by
  have hprod_exp : ∀ (m : ℕ) (z : Fin m → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      ∏ i, (1 - z i) ≤ Real.exp (- ∑ i, z i) := by
    intro m
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
        intro z hz
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ, neg_add, Real.exp_add]
        have h1 : 1 - z 0 ≤ Real.exp (-z 0) := by linarith [Real.add_one_le_exp (-z 0)]
        have h2 := ih (fun j => z j.succ) (fun j => hz j.succ)
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hz j.succ).2)
          (le_of_lt (Real.exp_pos _))
  have hone_sub_exp : ∀ u : ℝ, 0 ≤ u → (1 - u) * Real.exp u ≤ 1 := by
    intro u _
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hpos : 0 < Real.exp u := Real.exp_pos u
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hstep_ineq : ∀ S x : ℝ, 0 ≤ S → 0 ≤ x →
      2 + S - x - x * S ≤ (2 + x + S) * Real.exp (-x) := by
    intro S x hS0 hx0
    let f : ℝ → ℝ := fun t => (2 + t + S) - (2 + S - t - t * S) * Real.exp t
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt f (1 - (1 - t * (1 + S)) * Real.exp t) t := by
      intro t _
      have h1 : HasDerivAt (fun u => 2 + u + S) 1 t := by
        simpa using ((hasDerivAt_const t 2).add (hasDerivAt_id t)).add_const S
      have h2 : HasDerivAt (fun u => 2 + S - u - u * S) (-1 - S) t := by
        have hlin : (fun u => 2 + S - u - u * S) = (fun u => (2 + S) + (-1 - S) * u) := by
          ext u; ring
        rw [hlin]
        simpa using ((hasDerivAt_id t).const_mul (-1 - S)).const_add (2 + S)
      have h3 := h2.mul (Real.hasDerivAt_exp t)
      have h4 := h1.sub h3
      convert h4 using 1
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn (by fun_prop)
      · intro t ht
        exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hderiv t (interior_subset ht)).deriv]
        have hu : 0 ≤ t * (1 + S) := mul_nonneg ht0 (by linarith)
        have h1 : (1 - t * (1 + S)) * Real.exp t ≤ 1 := by
          calc (1 - t * (1 + S)) * Real.exp t ≤ (1 - t) * Real.exp t := by
                apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos t))
                nlinarith
            _ ≤ 1 := hone_sub_exp t ht0
        linarith
    have hf0 : f 0 = 0 := by simp [f]
    have hle := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
    rw [hf0] at hle
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hmul : 0 ≤ f x * Real.exp (-x) := mul_nonneg hle (le_of_lt hpos)
    have hexp : f x * Real.exp (-x) = (2 + x + S) * Real.exp (-x) - (2 + S - x - x * S) := by
      dsimp [f]
      rw [sub_mul, mul_assoc, ← Real.exp_add]
      simp
    linarith
  have hphi : ∀ (m : ℕ) (z : Fin m → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      2 * (∏ i, (1 - z i)) + ∑ i, z i * (∏ j ∈ Finset.univ.erase i, (1 - z j)) ≤
        (2 + ∑ i, z i) * Real.exp (- ∑ i, z i) := by
    intro m
    induction m with
    | zero =>
        intro z _
        simp
    | succ m ih =>
        intro z hz
        let x := z 0
        let z' : Fin m → ℝ := fun j => z j.succ
        have hz' : ∀ j, 0 ≤ z' j ∧ z' j ≤ 1 := fun j => hz j.succ
        let S' := ∑ j, z' j
        let P' := ∏ j, (1 - z' j)
        let R' := ∑ j, z' j * (∏ l ∈ Finset.univ.erase j, (1 - z' l))
        have hS'_nonneg : 0 ≤ S' := Finset.sum_nonneg fun j _ => (hz' j).1
        have hP'_le : P' ≤ Real.exp (-S') := hprod_exp m z' hz'
        have hih' : 2 * P' + R' ≤ (2 + S') * Real.exp (-S') := ih z' hz'
        have hprod_succ : ∏ i : Fin (m + 1), (1 - z i) = (1 - x) * P' := Fin.prod_univ_succ _
        have hsum_succ : ∑ i : Fin (m + 1), z i * (∏ l ∈ Finset.univ.erase i, (1 - z l)) =
            x * P' + (1 - x) * R' := by
          rw [Fin.sum_univ_succ]
          congr 1
          · have h0 : Finset.univ.erase (0 : Fin (m + 1)) = Finset.univ.image Fin.succ := by
              ext k
              simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_image, and_true, true_and]
              constructor
              · intro hk; exact ⟨k.pred hk, Fin.succ_pred k hk⟩
              · rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j
            rw [h0, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)]
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            have hj : (Finset.univ.erase j.succ).image Fin.val = _ := rfl
            have heq : ∏ l ∈ Finset.univ.erase j.succ, (1 - z l) =
                (1 - x) * ∏ l ∈ Finset.univ.erase j, (1 - z' l) := by
              have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j.succ :=
                Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ h0_mem]
              congr 1
              apply Finset.prod_bij (fun l hl => l.pred (by
                have := (Finset.mem_erase.mp hl).1
                exact this))
              · intro l hl
                have hl0 := (Finset.mem_erase.mp hl).1
                have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                refine Finset.mem_erase.mpr ⟨fun h => hlj (by
                  have := congrArg Fin.succ h; rw [Fin.succ_pred] at this; exact this), Finset.mem_univ _⟩
              · intro a ha b hb h
                have := congrArg Fin.succ h
                rw [Fin.succ_pred, Fin.succ_pred] at this
                exact this
              · intro l hl
                refine ⟨l.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hl).1 (Fin.succ_injective _ h),
                    Finset.mem_univ _⟩⟩, Fin.pred_succ l⟩
              · intro l hl; simp [z']
            rw [heq]
            dsimp [z']
            ring
        have hcomb : 2 * ∏ i : Fin (m + 1), (1 - z i) +
              ∑ i : Fin (m + 1), z i * ∏ l ∈ Finset.univ.erase i, (1 - z l) =
            (1 - x) * (2 * P' + R') + x * P' := by
          rw [hprod_succ, hsum_succ]; ring
        have hstep1 : (1 - x) * (2 * P' + R') + x * P' ≤
            (1 - x) * ((2 + S') * Real.exp (-S')) + x * Real.exp (-S') := by
          have hx0 : 0 ≤ x := (hz 0).1
          have h1x : 0 ≤ 1 - x := sub_nonneg.mpr (hz 0).2
          exact add_le_add (mul_le_mul_of_nonneg_left hih' h1x) (mul_le_mul_of_nonneg_left hP'_le hx0)
        have hstep2 : (1 - x) * ((2 + S') * Real.exp (-S')) + x * Real.exp (-S') =
            (2 + S' - x - x * S') * Real.exp (-S') := by ring
        have hstep3 : (2 + S' - x - x * S') * Real.exp (-S') ≤
            ((2 + x + S') * Real.exp (-x)) * Real.exp (-S') :=
          mul_le_mul_of_nonneg_right (hstep_ineq S' x hS'_nonneg (hz 0).1) (le_of_lt (Real.exp_pos (-S')))
        have hS_eq : ∑ i : Fin (m + 1), z i = x + S' := Fin.sum_univ_succ z
        have hexp_mul : ((2 + x + S') * Real.exp (-x)) * Real.exp (-S') =
            (2 + ∑ i : Fin (m + 1), z i) * Real.exp (- ∑ i : Fin (m + 1), z i) := by
          rw [hS_eq, mul_assoc, ← Real.exp_add, show -x + -S' = -(x + S') by ring]
          ring
        linarith
  have hconvex : ∀ S : ℝ, 0 ≤ S → S ≤ 2 →
      (2 + S) * Real.exp (-S) + (1 - 2 * Real.exp (-2)) * S ≤ 2 := by
    intro S hS0 hS2
    let g : ℝ → ℝ := fun t => (2 + t) * Real.exp (-t) + (1 - 2 * Real.exp (-2)) * t
    have hg1 : ∀ t, HasDerivAt g (-(1 + t) * Real.exp (-t) + (1 - 2 * Real.exp (-2))) t := by
      intro t
      have ha : HasDerivAt (fun u => 2 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have hb : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hc : HasDerivAt (fun u => (1 - 2 * Real.exp (-2)) * u) (1 - 2 * Real.exp (-2)) t := by
        simpa using (hasDerivAt_id t).const_mul (1 - 2 * Real.exp (-2))
      convert (ha.mul hb).add hc using 1
      ring
    have hg2 : ∀ t, HasDerivAt (fun u => -(1 + u) * Real.exp (-u) + (1 - 2 * Real.exp (-2)))
        (t * Real.exp (-t)) t := by
      intro t
      have ha : HasDerivAt (fun u => -(1 + u)) (-1) t :=
        ((hasDerivAt_id t).const_add 1).neg
      have hb : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      convert (ha.mul hb).add_const (1 - 2 * Real.exp (-2)) using 1
      ring
    have hd1 : deriv g = fun u => -(1 + u) * Real.exp (-u) + (1 - 2 * Real.exp (-2)) := by
      ext u; exact (hg1 u).deriv
    have hconv : ConvexOn ℝ (Set.Icc 0 2) g := by
      apply convexOn_of_deriv2_nonneg (convex_Icc 0 2)
      · exact Continuous.continuousOn (by fun_prop)
      · intro t _
        exact (hg1 t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [hd1]
        exact (hg2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by rw [interior_Icc] at ht; exact ht.1)
        change 0 ≤ deriv (deriv g) t
        rw [hd1, (hg2 t).deriv]
        exact mul_nonneg ht0 (le_of_lt (Real.exp_pos (-t)))
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 2 := ⟨le_rfl, by norm_num⟩
    have h2_mem : (2 : ℝ) ∈ Set.Icc 0 2 := ⟨by norm_num, le_rfl⟩
    have ha0 : 0 ≤ 1 - S / 2 := by linarith
    have hb0 : 0 ≤ S / 2 := by linarith
    have hab : (1 - S / 2) + S / 2 = 1 := by ring
    have hS_eq : (1 - S / 2) • (0 : ℝ) + (S / 2) • (2 : ℝ) = S := by simp
    have hineq := hconv.2 h0_mem h2_mem ha0 hb0 hab
    rw [hS_eq] at hineq
    have hg0 : g 0 = 2 := by simp [g]
    have hg2_val : g 2 = 2 := by dsimp [g]; ring
    rw [hg0, hg2_val] at hineq
    have hrhs : (1 - S / 2) • (2 : ℝ) + (S / 2) • (2 : ℝ) = 2 := by simp; ring
    linarith
  have hS0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy i).1
  have hbound := hphi n y hy
  have hconv_s := hconvex (∑ i, y i) hS0 hS
  linarith

/-! ## 7b. Exact `(1 - 2e^{-2})` Lower Bound & `(30/31, 8/9)` Upper Bounds -/

/-- Layer-cake interval weights `(w, τ)` from a sorted threshold list. -/
def layerIntervals : List ℝ → List (ℝ × ℝ)
  | a :: b :: rest => (b - a, b) :: layerIntervals (b :: rest)
  | _ => []

theorem layerIntervals_nonneg : ∀ (T : List ℝ), T.Pairwise (· ≤ ·) →
    ∀ dt ∈ layerIntervals T, 0 ≤ dt.1
  | [], _, _, h => by simp [layerIntervals] at h
  | [_], _, _, h => by simp [layerIntervals] at h
  | a :: b :: rest, hT, dt, hdt => by
      rcases List.pairwise_cons.mp hT with ⟨ha, hT'⟩
      simp only [layerIntervals, List.mem_cons] at hdt
      rcases hdt with rfl | hdt
      · exact sub_nonneg.mpr (ha b (by simp))
      · exact layerIntervals_nonneg (b :: rest) hT' dt hdt

theorem layerIntervals_snd_ge : ∀ (b : ℝ) (rest : List ℝ), (b :: rest).Pairwise (· ≤ ·) →
    ∀ dt ∈ layerIntervals (b :: rest), b ≤ dt.2
  | _, [], _, _, h => by simp [layerIntervals] at h
  | b, c :: rest', hT, dt, hdt => by
      rcases List.pairwise_cons.mp hT with ⟨hb, hT'⟩
      simp only [layerIntervals, List.mem_cons] at hdt
      have hbc : b ≤ c := hb c (by simp)
      rcases hdt with rfl | hdt
      · exact hbc
      · exact le_trans hbc (layerIntervals_snd_ge c rest' hT' dt hdt)

theorem layerIntervals_sum :
    ∀ (T : List ℝ) (a : ℝ) (rest : List ℝ), T = a :: rest → T.Pairwise (· ≤ ·) →
      ∀ x ∈ T, ((layerIntervals T).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum = x - a
  | [], _, _, h, _, _, _ => by cases h
  | a :: [], _, _, hEq, _, x, hx => by
      cases hEq
      simp only [List.mem_singleton] at hx
      subst hx
      simp [layerIntervals]
  | a :: b :: rest'', _, _, hEq, hpw, x, hx => by
      cases hEq
      rcases List.pairwise_cons.mp hpw with ⟨ha, hpw'⟩
      have hab : a ≤ b := ha b (by simp)
      simp only [layerIntervals, List.map_cons, List.sum_cons]
      by_cases hbx : b ≤ x
      · have hxb : x ∈ b :: rest'' := by
          rcases List.mem_cons.mp hx with hxa_eq | hmem
          · have : a = b := le_antisymm hab (hxa_eq ▸ hbx)
            rw [← hxa_eq] at *; rw [this]; exact List.mem_cons_self
          · exact hmem
        simp only [hbx, ↓reduceIte]
        rw [layerIntervals_sum (b :: rest'') b rest'' rfl hpw' x hxb]
        ring
      · have hnot : ∀ dt ∈ layerIntervals (b :: rest''), ¬ dt.2 ≤ x := fun dt hdt hle =>
          hbx (le_trans (layerIntervals_snd_ge b rest'' hpw' dt hdt) hle)
        have hzero : ((layerIntervals (b :: rest'')).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum = 0 := by
          have : ((layerIntervals (b :: rest'')).map fun dt => if dt.2 ≤ x then dt.1 else 0) =
              ((layerIntervals (b :: rest'')).map fun _ => (0 : ℝ)) :=
            List.map_congr_left fun dt hdt => by simp [hnot dt hdt]
          rw [this, List.map_const', List.sum_replicate, nsmul_zero]
        have hxa : x = a := by
          rcases List.mem_cons.mp hx with hxa_eq | hmem
          · exact hxa_eq
          · exfalso
            rcases List.mem_cons.mp hmem with hxb_eq | hmem'
            · exact hbx (le_of_eq hxb_eq.symm)
            · exact hbx ((List.pairwise_cons.mp hpw').1 x hmem')
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hbx h)), hzero, hxa]
        ring

private theorem card_fin_filter_eq (l : List ℝ) (t : ℝ) :
    (Finset.univ.filter fun i : Fin l.length => t ≤ l[i]).card =
      (l.filter fun x => decide (t ≤ x)).length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      rw [Finset.card_filter]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin ys.length, if t ≤ (y :: ys)[i.succ] then 1 else 0) =
          (ys.filter fun x => decide (t ≤ x)).length := by
        rw [← ih, Finset.card_filter]; rfl
      rw [htail]
      by_cases hy : t ≤ y
      · simp [hy, Nat.add_comm]
      · simp [hy]

private theorem card_filter_lt_eq (K : List ℝ) (m : ℕ) :
    (Finset.univ.filter fun i : Fin K.length => i.1 < m).card = min m K.length := by
  induction K with
  | nil => simp
  | cons _ _ _ =>
      calc (Finset.univ.filter fun i : Fin (_ + 1) => i.1 < m).card
          = ((Finset.range m).filter (· < _ + 1)).card := by
              apply Finset.card_bij (fun i _ => i.1)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, i.2⟩
              · intro a _ b _ hab; exact Fin.ext hab
              · intro b hb
                simp only [Finset.mem_filter, Finset.mem_range] at hb
                exact ⟨⟨b, hb.2⟩, by simp [hb.1], rfl⟩
        _ = (Finset.range (min m (_ + 1))).card := by
              congr 1; ext x; simp [lt_min_iff]
        _ = min m (_ + 1) := Finset.card_range _

private theorem sum_filter_lt2_eq_take2 : ∀ (K : List ℝ),
    ∑ i ∈ (Finset.univ.filter fun i : Fin K.length => i.1 < 2), K[i] = (K.take 2).sum
  | [] => by simp
  | [a] => by simp
  | a :: b :: rest' => by
      rw [List.take_succ_cons, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_cons,
        List.sum_nil, add_zero]
      have hset : Finset.univ.filter (fun i : Fin (a :: b :: rest').length => i.1 < 2) = {0, 1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      have hne : (0 : Fin (a :: b :: rest').length) ≠ 1 := by simp
      rw [hset, Finset.sum_pair hne]
      rfl

theorem topKSum2_layer_cake {l T' : List ℝ} (hpw : (0 :: T').Pairwise (· ≤ ·))
    (hl : ∀ x ∈ l, 0 ≤ x ∧ x ∈ (0 :: T')) :
    topKSum 2 l =
      ((layerIntervals (0 :: T')).map fun dt =>
        dt.1 * ((min 2 (l.filter fun x => decide (dt.2 ≤ x)).length : ℕ) : ℝ)).sum := by
  have hle : topKSum 2 l ≤
      ((layerIntervals (0 :: T')).map fun dt =>
        dt.1 * ((min 2 (l.filter fun x => decide (dt.2 ≤ x)).length : ℕ) : ℝ)).sum := by
    obtain ⟨S, hS2, hSeq⟩ := topKSum_attained 2 l
    rw [hSeq]
    have hswap : ∀ (I : List (ℝ × ℝ)),
        (∑ i ∈ S, (I.map fun dt => if dt.2 ≤ l[i] then dt.1 else 0).sum) =
          (I.map fun dt => dt.1 * (((S.filter fun i => dt.2 ≤ l[i]).card : ℕ) : ℝ)).sum := by
      intro I
      induction I with
      | nil => simp
      | cons dt rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
    have hterm : ∀ i ∈ S, l[i] =
        ((layerIntervals (0 :: T')).map fun dt => if dt.2 ≤ l[i] then dt.1 else 0).sum := by
      intro i _
      have hmem : l[i] ∈ 0 :: T' := (hl l[i] (List.getElem_mem _)).2
      simpa using (layerIntervals_sum (0 :: T') 0 T' rfl hpw l[i] hmem).symm
    rw [Finset.sum_congr rfl hterm, hswap]
    apply list_sum_map_le
    intro dt hdt
    apply mul_le_mul_of_nonneg_left _ (layerIntervals_nonneg (0 :: T') hpw dt hdt)
    norm_cast
    apply le_min
    · exact (Finset.card_filter_le _ _).trans hS2
    · have hsub : (S.filter fun i => dt.2 ≤ l[i]) ⊆
          Finset.univ.filter fun i : Fin l.length => dt.2 ≤ l[i] := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans_eq (card_fin_filter_eq l dt.2)
  have hge : ((layerIntervals (0 :: T')).map fun dt =>
        dt.1 * ((min 2 (l.filter fun x => decide (dt.2 ≤ x)).length : ℕ) : ℝ)).sum ≤
      topKSum 2 l := by
    let ls := l.mergeSort (fun a b => decide (b ≤ a))
    have hperm : l.Perm ls := (List.mergeSort_perm _ _).symm
    have hpw_ls : ls.Pairwise (fun a b => b ≤ a) := by
      have hp := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
        (fun a b => by
          by_cases h : b ≤ a
          · simp [h]
          · have h' : a ≤ b := le_of_not_ge h; simp [h'])
        l
      exact hp.imp (fun {a b} h => of_decide_eq_true h)
    have htake_le : (ls.take 2).sum ≤ topKSum 2 l := by
      rw [topKSum_perm hperm]
      let T : Finset (Fin ls.length) :=
        Finset.univ.filter fun i : Fin ls.length => i.1 < 2
      have hT2 : T.card ≤ 2 := by
        calc T.card ≤ (Finset.univ.filter fun i : Fin ls.length => i.1 < min 2 ls.length).card := by
              apply Finset.card_le_card
              intro i hi
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact lt_min hi i.2
          _ = min (min 2 ls.length) ls.length := card_filter_lt_eq ls (min 2 ls.length)
          _ ≤ 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hTsum : ∑ i ∈ T, ls[i] = (ls.take 2).sum := sum_filter_lt2_eq_take2 ls
      rw [← hTsum]
      exact topKSum_ge_subset 2 ls hT2
    have htake_eq : (ls.take 2).sum =
        ((layerIntervals (0 :: T')).map fun dt =>
          dt.1 * (((ls.take 2).filter fun x => decide (dt.2 ≤ x)).length : ℝ)).sum := by
      have hsub_mem : ∀ x ∈ ls.take 2, x ∈ (0 :: T') := fun x hx =>
        (hl x (hperm.mem_iff.mpr (List.mem_of_mem_take hx))).2
      have hterm : ∀ x ∈ ls.take 2, x =
          ((layerIntervals (0 :: T')).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum := by
        intro x hx
        simpa using (layerIntervals_sum (0 :: T') 0 T' rfl hpw x (hsub_mem x hx)).symm
      have hK_add : ∀ (K : List ℝ) (f g : ℝ → ℝ),
          (K.map fun x => f x + g x).sum = (K.map f).sum + (K.map g).sum := by
        intro K f g
        induction K with
        | nil => simp
        | cons k ks ihk => simp only [List.map_cons, List.sum_cons, ihk]; ring
      have hswap : ∀ (K : List ℝ) (I : List (ℝ × ℝ)),
          (K.map fun x => (I.map fun dt => if dt.2 ≤ x then dt.1 else 0).sum).sum =
            (I.map fun dt => dt.1 * ((K.filter fun x => decide (dt.2 ≤ x)).length : ℝ)).sum := by
        intro K I
        induction I with
        | nil => simp
        | cons dt rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [hK_add K (fun x => if dt.2 ≤ x then dt.1 else 0)
              (fun x => (rest.map fun d => if d.2 ≤ x then d.1 else 0).sum), ih]
            congr 1
            clear ih
            induction K with
            | nil => simp
            | cons k ks ihk =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                by_cases hk : dt.2 ≤ k
                · simp [hk]; rw [ihk]; ring
                · simp [hk, ihk]
      have hm : ls.take 2 = (ls.take 2).map fun x =>
          ((layerIntervals (0 :: T')).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum := by
        have hid : ls.take 2 = (ls.take 2).map id := (List.map_id _).symm
        calc ls.take 2 = (ls.take 2).map id := hid
          _ = (ls.take 2).map fun x =>
              ((layerIntervals (0 :: T')).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum :=
            List.map_congr_left hterm
      calc (ls.take 2).sum = ((ls.take 2).map fun x =>
            ((layerIntervals (0 :: T')).map fun dt => if dt.2 ≤ x then dt.1 else 0).sum).sum := by
              rw [← hm]
        _ = ((layerIntervals (0 :: T')).map fun dt =>
            dt.1 * (((ls.take 2).filter fun x => decide (dt.2 ≤ x)).length : ℝ)).sum :=
            hswap (ls.take 2) (layerIntervals (0 :: T'))
    have hcount_eq : ∀ dt : ℝ × ℝ,
        ((ls.take 2).filter fun x => decide (dt.2 ≤ x)).length =
          min 2 (l.filter fun x => decide (dt.2 ≤ x)).length := by
      intro dt
      have hpf : (l.filter fun x => decide (dt.2 ≤ x)).length =
          (ls.filter fun x => decide (dt.2 ≤ x)).length := (hperm.filter _).length_eq
      rw [hpf]
      revert hpw_ls
      cases ls with
      | nil => intro _; simp
      | cons a rest =>
          intro hpw_ls
          cases rest with
          | nil =>
              simp only [List.take_succ_cons, List.filter_cons, List.filter_nil]
              by_cases ha : dt.2 ≤ a <;> simp [ha]
          | cons b rest' =>
              rcases List.pairwise_cons.mp hpw_ls with ⟨hba_all, hpw_ls'⟩
              have hba : b ≤ a := hba_all b (by simp)
              by_cases hb : dt.2 ≤ b
              · have ha : dt.2 ≤ a := le_trans hb hba
                simp [List.take_succ_cons, ha, hb]
              · have hrest_nil : (rest'.filter fun x => decide (dt.2 ≤ x)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx hdec
                  exact hb (le_trans (of_decide_eq_true hdec) ((List.pairwise_cons.mp hpw_ls').1 x hx))
                by_cases ha : dt.2 ≤ a <;>
                  simp [List.take_succ_cons, ha, hb, hrest_nil]
    rw [htake_eq] at htake_le
    refine le_trans (le_of_eq ?_) htake_le
    congr 1
    exact List.map_congr_left fun dt _ => by rw [hcount_eq dt]
  exact le_antisymm hle hge

/-- Expected `min 2 (s + ∑ Bernoulli(p_i))` over independent Bernoulli variables. -/
def bernMin2 : ℕ → List ℝ → ℝ
  | s, [] => ((min 2 s : ℕ) : ℝ)
  | s, p :: ps => (1 - p) * bernMin2 s ps + p * bernMin2 (s + 1) ps

theorem bernMin2_ge2 {s : ℕ} (hs : 2 ≤ s) (ps : List ℝ) :
    bernMin2 s ps = 2 := by
  induction ps generalizing s with
  | nil => simp [bernMin2, min_eq_left hs]
  | cons p ps ih =>
      simp only [bernMin2]
      rw [ih hs, ih (le_trans hs (Nat.le_succ s))]
      ring

theorem bernMin2_one (ps : List ℝ) :
    bernMin2 1 ps = 2 - (ps.map fun q => 1 - q).prod := by
  induction ps with
  | nil => simp [bernMin2]; norm_num
  | cons p ps ih =>
      simp only [bernMin2, List.map_cons, List.prod_cons, bernMin2_ge2 (by decide : 2 ≤ 2)]
      rw [ih]
      ring

theorem bernMin2_zero_fin : ∀ (m : ℕ) (y : Fin m → ℝ),
    bernMin2 0 ((List.finRange m).map y) =
      2 - 2 * (∏ i, (1 - y i)) - ∑ i, y i * (∏ j ∈ Finset.univ.erase i, (1 - y j)) := by
  intro m
  induction m with
  | zero => intro y; simp [bernMin2]
  | succ m ih =>
      intro y
      rw [List.finRange_succ, List.map_cons, List.map_map, bernMin2]
      have h0 : (y 0) = y 0 := rfl
      let y' : Fin m → ℝ := fun j => y j.succ
      have ih' := ih y'
      change (1 - y 0) * bernMin2 0 ((List.finRange m).map y') +
          y 0 * bernMin2 1 ((List.finRange m).map y') = _
      rw [ih', bernMin2_one]
      have hprod_map : (((List.finRange m).map y').map fun q => 1 - q).prod = ∏ j : Fin m, (1 - y' j) := by
        have hgen : ∀ (k : ℕ) (z : Fin k → ℝ),
            (((List.finRange k).map z).map fun q => 1 - q).prod = ∏ j : Fin k, (1 - z j) := by
          intro k
          induction k with
          | zero => intro z; simp
          | succ k ihk =>
              intro z
              rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons, Fin.prod_univ_succ]
              congr 1
              simpa [List.map_map, Function.comp_def] using ihk (fun j => z j.succ)
        exact hgen m y'
      rw [hprod_map, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hsum_erase : ∑ j : Fin m, y j.succ * (∏ k ∈ Finset.univ.erase j.succ, (1 - y k)) =
          (1 - y 0) * ∑ j : Fin m, y' j * (∏ k ∈ Finset.univ.erase j, (1 - y' k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinj : (∏ k ∈ Finset.univ.erase j.succ, (1 - y k)) =
            (1 - y 0) * ∏ k ∈ Finset.univ.erase j, (1 - y' k) := by
          have hmem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j.succ :=
            Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hmem]
          congr 1
          refine Finset.prod_bij (fun k _ => k.pred (by
              intro h0
              have hk := Finset.mem_erase.mp (by assumption : k ∈ (Finset.univ.erase j.succ).erase 0)
              exact hk.1 h0)) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
            intro hpred
            apply hk.2
            have := congrArg Fin.succ hpred
            simpa [Fin.succ_pred _ hk.1] using this
          · intro a ha b hb hab
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
            have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
            have := congrArg Fin.succ hab
            simpa [Fin.succ_pred _ ha0, Fin.succ_pred _ hb0] using this
          · intro b hb
            refine ⟨b.succ, ?_, Fin.pred_succ _⟩
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
            exact ⟨Fin.succ_ne_zero b, fun h => hb (Fin.succ_inj.mp h)⟩
          · intro k hk
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            simp [y', Fin.succ_pred _ hk0]
        rw [hinj]; ring
      have her0 : (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 - y k)) = ∏ j : Fin m, (1 - y' j) := by
        refine Finset.prod_bij (fun k _ => k.pred (Finset.mem_erase.mp (by assumption)).1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          simpa [Fin.succ_pred _ ha0, Fin.succ_pred _ hb0] using congrArg Fin.succ hab
        · intro b _; exact ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b, Finset.mem_univ _⟩, Fin.pred_succ _⟩
        · intro k hk
          simp [y', Fin.succ_pred _ (Finset.mem_erase.mp hk).1]
      rw [her0, hsum_erase]
      dsimp [y']
      ring

theorem bernMin2_mono_s {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    bernMin2 s₁ ps ≤ bernMin2 s₂ ps := by
  induction ps generalizing s₁ s₂ with
  | nil => simp only [bernMin2]; norm_cast; omega
  | cons p ps ih =>
      simp only [bernMin2]
      have hp := hps p (by simp)
      have h1 := ih hs (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have h2 := ih (Nat.succ_le_succ hs) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left h2 hp.1)

theorem bernMin2_mono : ∀ (ps ps' : List ℝ) (s : ℕ) (hlen : ps.length = ps'.length),
    (∀ (i : ℕ) (hi : i < ps.length),
      0 ≤ ps[i]'hi ∧ ps[i]'hi ≤ ps'[i]'(hlen ▸ hi) ∧ ps'[i]'(hlen ▸ hi) ≤ 1) →
    bernMin2 s ps ≤ bernMin2 s ps'
  | [], [], s, _, _ => le_rfl
  | p :: ps, p' :: ps', s, hlen, hb => by
      have hlen' : ps.length = ps'.length := Nat.add_right_cancel hlen
      have hp0 : 0 ≤ p ∧ p ≤ p' ∧ p' ≤ 1 := hb 0 (by simp)
      have htail : ∀ (i : ℕ) (hi : i < ps.length),
          0 ≤ ps[i]'hi ∧ ps[i]'hi ≤ ps'[i]'(hlen' ▸ hi) ∧ ps'[i]'(hlen' ▸ hi) ≤ 1 :=
        fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)
      have hps'_b : ∀ q ∈ ps', 0 ≤ q ∧ q ≤ 1 := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have hi' : i < ps.length := hlen' ▸ hi
        exact ⟨le_trans (htail i hi').1 (htail i hi').2.1, (htail i hi').2.2⟩
      have ih1 := bernMin2_mono ps ps' s hlen' htail
      have ih2 := bernMin2_mono ps ps' (s + 1) hlen' htail
      have hs_mono := bernMin2_mono_s (Nat.le_succ s) ps' hps'_b
      simp only [bernMin2]
      calc (1 - p) * bernMin2 s ps + p * bernMin2 (s + 1) ps
          ≤ (1 - p) * bernMin2 s ps' + p * bernMin2 (s + 1) ps' :=
            add_le_add (mul_le_mul_of_nonneg_left ih1 (by linarith))
              (mul_le_mul_of_nonneg_left ih2 hp0.1)
        _ = bernMin2 s ps' + p * (bernMin2 (s + 1) ps' - bernMin2 s ps') := by ring
        _ ≤ bernMin2 s ps' + p' * (bernMin2 (s + 1) ps' - bernMin2 s ps') := by
            gcongr; linarith
        _ = (1 - p') * bernMin2 s ps' + p' * bernMin2 (s + 1) ps' := by ring

theorem sampleList_prob_range {n : ℕ} (inst : Instance n) (L : List (Fin n)) (P : (Fin n → ℝ) → Prop)
    [DecidablePred P] (obs : Fin n → ℝ) :
    0 ≤ sampleList inst L (fun ω => if P ω then 1 else 0) obs ∧
      sampleList inst L (fun ω => if P ω then 1 else 0) obs ≤ 1 := by
  constructor
  · have h := sampleList_mono inst L (fun ω => show (0 : ℝ) ≤ if P ω then 1 else 0 by split_ifs <;> norm_num) obs
    simpa [sampleList_const] using h
  · have h := sampleList_mono inst L (fun ω => show (if P ω then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num) obs
    simpa [sampleList_const] using h

theorem sampleList_insp_cap_le {n : ℕ} (inst : Instance n) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U) (L : List (Fin n)),
      L.Nodup → U.toList.Perm L → ∀ (obs : Fin n → ℝ) (i : Fin n), i ∈ U →
      ∀ (f : ℝ → ℝ), (∀ v, 0 ≤ f v) →
      sampleList inst L (fun ω => if i ∈ (runPolicy π ω).1 then f (ω i) else 0) obs ≤
        (1 - sampleList inst L (fun ω => if i ∈ (runPolicy π ω).2 then 1 else 0) obs) *
          ((inst.boxes i).support.map fun pv => pv.1 * f pv.2).sum
  | U, .stop So Sc ho hc hh ht, L, _hnd, _hUL, obs, i, hiU, f, hf => by
      have hiSo : i ∉ So := fun h => (Finset.mem_sdiff.mp (ho h)).2 hiU
      have hzero : (fun ω : Fin n → ℝ => if i ∈ (runPolicy (.stop So Sc ho hc hh ht) ω).1 then f (ω i) else 0) =
          fun _ => 0 := by
        ext ω; rw [ite_eq_right]; intro h; exact absurd h (by simpa [runPolicy] using hiSo)
      have hclosed : (fun ω : Fin n → ℝ => if i ∈ (runPolicy (.stop So Sc ho hc hh ht) ω).2 then (1 : ℝ) else 0) =
          fun _ => if i ∈ Sc then 1 else 0 := by
        ext ω; exact if_congr (by simp only [runPolicy]) rfl rfl
      rw [hzero, hclosed, sampleList_const]
      have hprob := sampleList_prob_range inst L (fun _ => i ∈ Sc) obs
      have hsum_nn : 0 ≤ ((inst.boxes i).support.map fun pv => pv.1 * f pv.2).sum :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨pv, hpv, rfl⟩
          exact mul_nonneg ((inst.boxes i).prob_nonneg pv hpv) (hf pv.2)
      exact mul_nonneg (sub_nonneg.mpr hprob.2) hsum_nn
  | U, .inspect j hj cont, L, hnd, hUL, obs, i, hiU, f, hf => by
      have hperm_j : L.Perm (j :: (U.erase j).toList) := by
        refine hUL.symm.trans ?_
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩)]
        intro x
        simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
        by_cases hxj : x = j
        · subst hxj; simp [hj]
        · simp [hxj]
      have hj_nodup : (j :: (U.erase j).toList).Nodup :=
        List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
      have hrun1 : (fun ω : Fin n → ℝ => if i ∈ (runPolicy (.inspect j hj cont) ω).1 then f (ω i) else 0) =
          fun ω => if i ∈ (runPolicy (cont (ω j)) ω).1 then f (ω i) else 0 := by
        ext ω; exact if_congr (by simp only [runPolicy]) rfl rfl
      have hrun2 : (fun ω : Fin n → ℝ => if i ∈ (runPolicy (.inspect j hj cont) ω).2 then (1 : ℝ) else 0) =
          fun ω => if i ∈ (runPolicy (cont (ω j)) ω).2 then 1 else 0 := by
        ext ω; exact if_congr (by simp only [runPolicy]) rfl rfl
      rw [hrun1, hrun2, sampleList_perm inst hperm_j hnd, sampleList_perm inst hperm_j hnd]
      simp only [sampleList]
      have hcongr1 : ∀ pv ∈ (inst.boxes j).support,
          sampleList inst (U.erase j).toList
            (fun ω => if i ∈ (runPolicy (cont (ω j)) ω).1 then f (ω i) else 0)
            (Function.update obs j pv.2) =
          sampleList inst (U.erase j).toList
            (fun ω => if i ∈ (runPolicy (cont pv.2) ω).1 then f (ω i) else 0)
            (Function.update obs j pv.2) := by
        intro pv _
        apply sampleList_congr_eq_on
        intro ω hω
        have hj_mem : j ∉ (U.erase j).toList := by simp
        have hωj : ω j = pv.2 := by simpa using hω j hj_mem
        rw [hωj]
      have hcongr2 : ∀ pv ∈ (inst.boxes j).support,
          sampleList inst (U.erase j).toList
            (fun ω => if i ∈ (runPolicy (cont (ω j)) ω).2 then (1 : ℝ) else 0)
            (Function.update obs j pv.2) =
          sampleList inst (U.erase j).toList
            (fun ω => if i ∈ (runPolicy (cont pv.2) ω).2 then (1 : ℝ) else 0)
            (Function.update obs j pv.2) := by
        intro pv _
        apply sampleList_congr_eq_on
        intro ω hω
        have hj_mem : j ∉ (U.erase j).toList := by simp
        have hωj : ω j = pv.2 := by simpa using hω j hj_mem
        rw [hωj]
      by_cases hji : j = i
      · subst hji
        have hsc0 : ∀ pv ∈ (inst.boxes j).support,
            sampleList inst (U.erase j).toList
              (fun ω => if j ∈ (runPolicy (cont (ω j)) ω).2 then (1 : ℝ) else 0)
              (Function.update obs j pv.2) = 0 := by
          intro pv _
          rw [hcongr2 pv ‹_›]
          have hzero : (fun ω => if j ∈ (runPolicy (cont pv.2) ω).2 then (1 : ℝ) else 0) = fun _ => 0 := by
            ext ω
            have hnot : j ∉ (runPolicy (cont pv.2) ω).2 := fun hmem => by
              have hsub := (runPolicy_spec (cont pv.2) ω).2.1 hmem
              simp at hsub
            simp [hnot]
          rw [hzero, sampleList_const]
        have hrhs_sum0 : ((inst.boxes j).support.map fun pv =>
            pv.1 * sampleList inst (U.erase j).toList
              (fun ω => if j ∈ (runPolicy (cont (ω j)) ω).2 then (1 : ℝ) else 0)
              (Function.update obs j pv.2)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨pv, hpv, rfl⟩
          rw [hsc0 pv hpv, mul_zero]
        rw [hrhs_sum0, sub_zero, one_mul]
        apply list_sum_map_le
        intro pv hpv
        apply mul_le_mul_of_nonneg_left _ ((inst.boxes j).prob_nonneg pv hpv)
        rw [hcongr1 pv hpv]
        have hle_pt : sampleList inst (U.erase j).toList
            (fun ω => if j ∈ (runPolicy (cont pv.2) ω).1 then f (ω j) else 0)
            (Function.update obs j pv.2) ≤
            sampleList inst (U.erase j).toList (fun _ => f pv.2) (Function.update obs j pv.2) := by
          rw [sampleList_congr_eq_on inst (U.erase j).toList
            (fun ω => if j ∈ (runPolicy (cont pv.2) ω).1 then f (ω j) else 0)
            (fun ω => if j ∈ (runPolicy (cont pv.2) ω).1 then f pv.2 else 0)
            (Function.update obs j pv.2) (fun ω hω => by
              have hj_mem : j ∉ (U.erase j).toList := by simp
              have hωj : ω j = pv.2 := by simpa using hω j hj_mem
              rw [hωj])]
          apply sampleList_mono
          intro ω
          split_ifs
          · exact le_rfl
          · exact hf pv.2
        simpa [sampleList_const] using hle_pt
      · have hi_er : i ∈ U.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hiU⟩
        have hlhs : ((inst.boxes j).support.map fun pv =>
            pv.1 * sampleList inst (U.erase j).toList
              (fun ω => if i ∈ (runPolicy (cont (ω j)) ω).1 then f (ω i) else 0)
              (Function.update obs j pv.2)).sum ≤
            ((inst.boxes j).support.map fun pv =>
              pv.1 * ((1 - sampleList inst (U.erase j).toList
                (fun ω => if i ∈ (runPolicy (cont (ω j)) ω).2 then (1 : ℝ) else 0)
                (Function.update obs j pv.2)) *
                ((inst.boxes i).support.map fun q => q.1 * f q.2).sum)).sum := by
          apply list_sum_map_le
          intro pv hpv
          apply mul_le_mul_of_nonneg_left _ ((inst.boxes j).prob_nonneg pv hpv)
          rw [hcongr1 pv hpv, hcongr2 pv hpv]
          exact sampleList_insp_cap_le inst (cont pv.2) (U.erase j).toList
            (Finset.nodup_toList _) (List.Perm.refl _) (Function.update obs j pv.2) i hi_er f hf
        have hfactor : ∀ (L : List (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (E : ℝ),
            (L.map fun pv => pv.1 * ((1 - g pv) * E)).sum =
              ((L.map Prod.fst).sum - (L.map fun pv => pv.1 * g pv).sum) * E := by
          intro L g E
          induction L with
          | nil => simp
          | cons pv rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
        rw [hfactor _ _ _, (inst.boxes j).prob_sum] at hlhs
        exact hlhs

/-- Recursive Bernoulli mixture over commitment choices `I` and observed values `obs`. -/
def mixExpect {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ) :
    List (Fin n) → (Finset (Fin n) → (Fin n → ℝ) → ℝ) → Finset (Fin n) → (Fin n → ℝ) → ℝ
  | [], f, I, obs => f I obs
  | i :: rest, f, I, obs =>
      pC i * mixExpect inst pC rest f I obs +
        (1 - pC i) * ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2)).sum

theorem mixExpect_congr_unused_obs {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (g : Finset (Fin n) → ℝ) (I : Finset (Fin n)) (obs₁ obs₂ : Fin n → ℝ) :
    mixExpect inst pC L (fun J _ => g J) I obs₁ =
      mixExpect inst pC L (fun J _ => g J) I obs₂ := by
  induction L generalizing I obs₁ obs₂ with
  | nil => rfl
  | cons i rest ih =>
      simp only [mixExpect]
      rw [ih I obs₁ obs₂]
      have hm : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I) (Function.update obs₁ i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I) (Function.update obs₂ i pv.2)) :=
        List.map_congr_left fun pv _ => by
          rw [ih (insert i I) (Function.update obs₁ i pv.2) (Function.update obs₂ i pv.2)]
      rw [hm]

theorem mixExpect_congr {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (f g : Finset (Fin n) → (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (obs : Fin n → ℝ) (h : ∀ J ω, f J ω = g J ω) :
    mixExpect inst pC L f I obs = mixExpect inst pC L g I obs := by
  induction L generalizing I obs with
  | nil => exact h I obs
  | cons i rest ih =>
      simp only [mixExpect]
      rw [ih I obs]
      have hm : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest g (insert i I) (Function.update obs i pv.2)) :=
        List.map_congr_left fun pv _ => by rw [ih (insert i I) (Function.update obs i pv.2)]
      rw [hm]

theorem mixExpect_add {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (f g : Finset (Fin n) → (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (obs : Fin n → ℝ) :
    mixExpect inst pC L (fun J ω => f J ω + g J ω) I obs =
      mixExpect inst pC L f I obs + mixExpect inst pC L g I obs := by
  induction L generalizing I obs with
  | nil => rfl
  | cons i rest ih =>
      simp only [mixExpect, ih]
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * (mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2) +
            mixExpect inst pC rest g (insert i I) (Function.update obs i pv.2))).sum =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2)).sum +
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest g (insert i I) (Function.update obs i pv.2)).sum := by
        induction (inst.boxes i).support with
        | nil => simp
        | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
      rw [hmap]
      ring

theorem mixExpect_smul {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (c : ℝ) (f : Finset (Fin n) → (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (obs : Fin n → ℝ) :
    mixExpect inst pC L (fun J ω => c * f J ω) I obs = c * mixExpect inst pC L f I obs := by
  induction L generalizing I obs with
  | nil => rfl
  | cons i rest ih =>
      simp only [mixExpect, ih]
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * (c * mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2))).sum =
          c * ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest f (insert i I) (Function.update obs i pv.2)).sum := by
        induction (inst.boxes i).support with
        | nil => simp
        | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
      rw [hmap]
      ring

theorem mixExpect_sum_list {α : Type*} {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (K : List α) (f : α → Finset (Fin n) → (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (obs : Fin n → ℝ) :
    mixExpect inst pC L (fun J ω => (K.map fun a => f a J ω).sum) I obs =
      (K.map fun a => mixExpect inst pC L (f a) I obs).sum := by
  induction K with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      clear f
      induction L generalizing I obs with
      | nil => rfl
      | cons i rest ih =>
          simp only [mixExpect, ih I obs, mul_zero, zero_add]
          have hzero : ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun _ _ => 0) (insert i I) (Function.update obs i pv.2)).sum = 0 := by
            have : ((inst.boxes i).support.map fun pv =>
                pv.1 * mixExpect inst pC rest (fun _ _ => 0) (insert i I) (Function.update obs i pv.2)) =
                ((inst.boxes i).support.map fun _ => (0 : ℝ)) := by
              apply List.map_congr_left
              intro pv _
              rw [ih (insert i I) (Function.update obs i pv.2), mul_zero]
            rw [this, List.map_const', List.sum_replicate, nsmul_zero]
          rw [hzero, mul_zero]
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, mixExpect_add, ih]

private theorem exists_pos_of_sum_one : ∀ (S : List (ℝ × ℝ)),
    (S.map Prod.fst).sum = 1 → (∀ pv ∈ S, 0 ≤ pv.1) → ∃ pv ∈ S, 0 < pv.1
  | [], h, _ => by simp at h
  | pv :: rest, hsum, hnn => by
      by_cases hp : 0 < pv.1
      · exact ⟨pv, by simp, hp⟩
      · have hp0 : pv.1 = 0 := le_antisymm (le_of_not_gt hp) (hnn pv (by simp))
        simp only [List.map_cons, List.sum_cons, hp0, zero_add] at hsum
        obtain ⟨q, hq, hq0⟩ := exists_pos_of_sum_one rest hsum (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
        exact ⟨q, List.mem_cons_of_mem _ hq, hq0⟩

theorem mixExpect_subset_range {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (hnd : L.Nodup) (g : Finset (Fin n) → ℝ) (B : ℝ)
    (I₀ : Finset (Fin n)) (hdisj : ∀ i ∈ L, i ∉ I₀)
    (hle : ∀ I, I₀ ⊆ I → I ⊆ I₀ ∪ L.toFinset → g I ≤ B)
    (hpC : ∀ i, 0 ≤ pC i ∧ pC i ≤ 1) (obs : Fin n → ℝ) :
    mixExpect inst pC L (fun J _ => g J) I₀ obs ≤ B := by
  induction L generalizing I₀ obs with
  | nil =>
      exact hle I₀ Subset.rfl (by simp)
  | cons i rest ih =>
      simp only [List.nodup_cons] at hnd
      have h1 : mixExpect inst pC rest (fun J _ => g J) I₀ obs ≤ B := by
        apply ih hnd.2 I₀ (fun j hj => hdisj j (List.mem_cons_of_mem _ hj))
        intro I hI0 hIsub
        apply hle I hI0
        exact hIsub.trans (Finset.union_subset_union_right (by simp))
      have h2 : ∀ pv ∈ (inst.boxes i).support,
          mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs i pv.2) ≤ B := by
        intro pv _
        apply ih hnd.2 (insert i I₀) (fun j hj hmem => by
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact hnd.1 hj
          · exact hdisj j (List.mem_cons_of_mem _ hj) hmem')
        intro I hI0 hIsub
        apply hle I (Subset.trans (Finset.subset_insert _ _) hI0)
        intro x hx
        rcases Finset.mem_union.mp (hIsub hx) with hxi | hxr
        · rcases Finset.mem_insert.mp hxi with rfl | hx0
          · simp
          · exact Finset.mem_union_left _ hx0
        · simp only [List.mem_toFinset] at hxr
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hxr))
      have hsum : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs i pv.2)).sum ≤ B := by
        have hm : ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs i pv.2)).sum ≤
            ((inst.boxes i).support.map fun pv => pv.1 * B).sum := by
          apply list_sum_map_le
          intro pv hpv
          exact mul_le_mul_of_nonneg_left (h2 pv hpv) ((inst.boxes i).prob_nonneg pv hpv)
        have hconst : ((inst.boxes i).support.map fun pv => pv.1 * B).sum =
            ((inst.boxes i).support.map Prod.fst).sum * B := by
          induction (inst.boxes i).support with
          | nil => simp
          | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [hconst, (inst.boxes i).prob_sum, one_mul] at hm
        exact hm
      simp only [mixExpect]
      have hpi := hpC i
      calc pC i * mixExpect inst pC rest (fun J _ => g J) I₀ obs +
            (1 - pC i) * ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs i pv.2)).sum
          ≤ pC i * B + (1 - pC i) * B :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hpi.1) (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hpi.2))
        _ = B := by ring

theorem exists_of_mixExpect_le {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (hpC : ∀ i, 0 ≤ pC i ∧ pC i ≤ 1) (L : List (Fin n)) (hnd : L.Nodup)
    (g : Finset (Fin n) → ℝ) (B : ℝ) (obs : Fin n → ℝ)
    (hB : B ≤ mixExpect inst pC L (fun J _ => g J) ∅ obs) :
    ∃ I : Finset (Fin n), B ≤ g I := by
  by_contra hnot
  push Not at hnot
  have hle : ∀ I, ∅ ⊆ I → I ⊆ ∅ ∪ L.toFinset → g I ≤ B := fun I _ _ => le_of_lt (hnot I)
  have hupp := mixExpect_subset_range inst pC L hnd g B ∅ (by simp) hle hpC obs
  have hlt : mixExpect inst pC L (fun J _ => g J) ∅ obs < B := by
    clear hB hle hupp
    have hstr : ∀ (M : List (Fin n)) (I₀ : Finset (Fin n)) (obs' : Fin n → ℝ),
        mixExpect inst pC M (fun J _ => g J) I₀ obs' < B := by
      intro M
      induction M with
      | nil => intro I₀ _; exact hnot I₀
      | cons i rest ih =>
          intro I₀ obs'
          have h1 : mixExpect inst pC rest (fun J _ => g J) I₀ obs' < B := ih I₀ obs'
          have h2 : ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i pv.2)).sum < B := by
            obtain ⟨pv₀, hpv₀, hp0⟩ := exists_pos_of_sum_one (inst.boxes i).support
              (inst.boxes i).prob_sum (inst.boxes i).prob_nonneg
            have hsum_strict : ∀ (S : List (ℝ × ℝ)),
                (∀ pv ∈ S, 0 ≤ pv.1 ∧ mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i pv.2) < B) →
                (∃ pv ∈ S, 0 < pv.1) →
                (S.map fun pv => pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i pv.2)).sum <
                  (S.map fun pv => pv.1 * B).sum := by
              intro S hS hex
              induction S with
              | nil => rcases hex with ⟨_, h, _⟩; cases h
              | cons a t iht =>
                  rcases hex with ⟨q, hq, hq0⟩
                  simp only [List.map_cons, List.sum_cons]
                  have ha := hS a (by simp)
                  rcases List.mem_cons.mp hq with rfl | hqt
                  · have hlt_a : q.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i q.2) < q.1 * B :=
                      mul_lt_mul_of_pos_left ha.2 hq0
                    have hle_t : (t.map fun pv => pv.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i pv.2)).sum ≤
                        (t.map fun pv => pv.1 * B).sum := by
                      apply list_sum_map_le
                      intro pv hpv
                      have hpvt := hS pv (List.mem_cons_of_mem _ hpv)
                      exact mul_le_mul_of_nonneg_left (le_of_lt hpvt.2) hpvt.1
                    linarith
                  · have hle_a : a.1 * mixExpect inst pC rest (fun J _ => g J) (insert i I₀) (Function.update obs' i a.2) ≤ a.1 * B :=
                      mul_le_mul_of_nonneg_left (le_of_lt ha.2) ha.1
                    have hlt_t := iht (fun pv hpv => hS pv (List.mem_cons_of_mem _ hpv)) ⟨q, hqt, hq0⟩
                    linarith
            have hs_lt := hsum_strict (inst.boxes i).support
              (fun pv hpv => ⟨(inst.boxes i).prob_nonneg pv hpv, ih (insert i I₀) (Function.update obs' i pv.2)⟩)
              ⟨pv₀, hpv₀, hp0⟩
            have hconst : ((inst.boxes i).support.map fun pv => pv.1 * B).sum =
                ((inst.boxes i).support.map Prod.fst).sum * B := by
              induction (inst.boxes i).support with
              | nil => simp
              | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
            rw [hconst, (inst.boxes i).prob_sum, one_mul] at hs_lt
            exact hs_lt
          simp only [mixExpect]
          have hpi := hpC i
          by_cases hp0 : pC i = 0
          · rw [hp0]; simpa using h2
          · by_cases hp1 : pC i = 1
            · rw [hp1]; simpa using h1
            · have hpos1 : 0 < pC i := lt_of_le_of_ne hpi.1 (Ne.symm hp0)
              have hpos2 : 0 < 1 - pC i := sub_pos.mpr (lt_of_le_of_ne hpi.2 hp1)
              have := add_lt_add (mul_lt_mul_of_pos_left h1 hpos1) (mul_lt_mul_of_pos_left h2 hpos2)
              linarith
    exact hstr L ∅ obs
  linarith

theorem mixExpect_congr_eq_on {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (L : List (Fin n)) (f g : Finset (Fin n) → (Fin n → ℝ) → ℝ)
    (I₀ : Finset (Fin n)) (obs : Fin n → ℝ)
    (heq : ∀ J ω, I₀ ⊆ J → J ⊆ I₀ ∪ L.toFinset → (∀ k ∉ L, ω k = obs k) → f J ω = g J ω) :
    mixExpect inst pC L f I₀ obs = mixExpect inst pC L g I₀ obs := by
  induction L generalizing I₀ obs with
  | nil => exact heq I₀ obs Subset.rfl (by simp) (fun _ _ => rfl)
  | cons i rest ih =>
      simp only [mixExpect]
      have h1 : mixExpect inst pC rest f I₀ obs = mixExpect inst pC rest g I₀ obs := by
        apply ih
        intro J ω hJI hJsub hω
        apply heq J ω hJI
        · exact hJsub.trans (Finset.union_subset_union_right (by simp))
        · intro k hk
          exact hω k (fun hkr => hk (List.mem_cons_of_mem _ hkr))
      have hmap : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest f (insert i I₀) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest g (insert i I₀) (Function.update obs i pv.2)) := by
        apply List.map_congr_left
        intro pv _
        congr 1
        apply ih
        intro J ω hJI hJsub hω
        apply heq J ω (Subset.trans (Finset.subset_insert _ _) hJI)
        · intro x hx
          rcases Finset.mem_union.mp (hJsub hx) with hxi | hxr
          · rcases Finset.mem_insert.mp hxi with rfl | hx0
            · simp
            · exact Finset.mem_union_left _ hx0
          · simp only [List.mem_toFinset] at hxr
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem i hxr))
        · intro k hk
          have hki : k ≠ i := fun h => hk (by subst h; simp)
          have hkr : k ∉ rest := fun h => hk (List.mem_cons_of_mem i h)
          rw [hω k hkr, Function.update_of_ne hki]
      rw [h1, hmap]

private theorem sampleList_update_unused {n : ℕ} (inst : Instance n)
    (g : (Fin n → ℝ) → ℝ) (i : Fin n) (v : ℝ)
    (hg : ∀ ω w, g (Function.update ω i w) = g ω) :
    ∀ (L : List (Fin n)) (obs : Fin n → ℝ),
      sampleList inst L g (Function.update obs i v) = sampleList inst L g obs
  | [], obs => hg obs v
  | k :: r, obs => by
      simp only [sampleList]
      congr 1
      apply List.map_congr_left
      intro qw _
      congr 1
      by_cases hki : k = i
      · subst hki
        have hupd : Function.update (Function.update obs k v) k qw.2 =
            Function.update obs k qw.2 := by
          ext x; by_cases hxk : x = k <;> simp [Function.update, hxk]
        rw [hupd]
      · have hupd : Function.update (Function.update obs i v) k qw.2 =
            Function.update (Function.update obs k qw.2) i v :=
          Function.update_comm (Ne.symm hki) v qw.2 obs
        rw [hupd, sampleList_update_unused inst g i v hg r (Function.update obs k qw.2)]

theorem mixExpect_eq_sampleList {n : ℕ} (inst : Instance n) (pC : Fin n → ℝ)
    (val : Finset (Fin n) → (Fin n → ℝ) → ℝ)
    (hunused : ∀ I j, j ∉ I → ∀ ω v, val I (Function.update ω j v) = val I ω) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (I₀ : Finset (Fin n)), (∀ i ∈ L, i ∉ I₀) →
      ∀ (obs : Fin n → ℝ),
      mixExpect inst pC L val I₀ obs =
        mixExpect inst pC L (fun I _ => sampleList inst L (val I) obs) I₀ obs
  | [], _, I₀, _, obs => rfl
  | i :: rest, hnd, I₀, hdisj, obs => by
      simp only [List.nodup_cons] at hnd
      have hdisj_r : ∀ j ∈ rest, j ∉ I₀ := fun j hj => hdisj j (List.mem_cons_of_mem _ hj)
      have hdisj_ins : ∀ j ∈ rest, j ∉ insert i I₀ := by
        intro j hj hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hnd.1 hj
        · exact hdisj_r j hj hmem'
      have hcongr_1 : mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs) I₀ obs =
          mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) obs) I₀ obs := by
        apply mixExpect_congr_eq_on
        intro J _ _ hJsub _
        have hiJ : i ∉ J := by
          intro hmem
          rcases Finset.mem_union.mp (hJsub hmem) with hi0 | hir
          · exact hdisj i (by simp) hi0
          · exact hnd.1 (List.mem_toFinset.mp hir)
        simp only [sampleList]
        have hsame : ∀ pv ∈ (inst.boxes i).support,
            sampleList inst rest (val J) (Function.update obs i pv.2) =
              sampleList inst rest (val J) obs := fun pv _ =>
          sampleList_update_unused inst (val J) i pv.2 (fun ω w => hunused J i hiJ ω w) rest obs
        have hsum1 : ((inst.boxes i).support.map fun pv =>
            pv.1 * sampleList inst rest (val J) (Function.update obs i pv.2)).sum =
            ((inst.boxes i).support.map Prod.fst).sum * sampleList inst rest (val J) obs := by
          have hmap : ((inst.boxes i).support.map fun pv =>
              pv.1 * sampleList inst rest (val J) (Function.update obs i pv.2)) =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * sampleList inst rest (val J) obs) := by
            apply List.map_congr_left
            intro pv hpv
            rw [hsame pv hpv]
          rw [hmap]
          induction (inst.boxes i).support with
          | nil => simp
          | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [hsum1, (inst.boxes i).prob_sum, one_mul]
      have hterm2 : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
            (insert i I₀) (Function.update obs i pv.2)).sum =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
              (insert i I₀) (Function.update obs i pv.2)).sum := by
        have hconst_in : ∀ pv ∈ (inst.boxes i).support,
            mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
              (insert i I₀) (Function.update obs i pv.2) =
            mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
              (insert i I₀) obs := by
          intro pv _
          exact mixExpect_congr_unused_obs inst pC rest _ (insert i I₀) _ _
        have hLHS_eq : ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
              (insert i I₀) (Function.update obs i pv.2)).sum =
            ((inst.boxes i).support.map Prod.fst).sum *
              mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
                (insert i I₀) obs := by
          have hm : ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
                (insert i I₀) (Function.update obs i pv.2)) =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs)
                  (insert i I₀) obs) := by
            apply List.map_congr_left
            intro pv hpv
            rw [hconst_in pv hpv]
          rw [hm]
          induction (inst.boxes i).support with
          | nil => simp
          | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
        rw [hLHS_eq, (inst.boxes i).prob_sum, one_mul]
        have hexp : ∀ I, sampleList inst (i :: rest) (val I) obs =
            ((inst.boxes i).support.map fun pv =>
              pv.1 * sampleList inst rest (val I) (Function.update obs i pv.2)).sum := fun _ => rfl
        have hswap : mixExpect inst pC rest (fun I _ => sampleList inst (i :: rest) (val I) obs) (insert i I₀) obs =
            ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
                (insert i I₀) obs).sum := by
          rw [mixExpect_congr inst pC rest _ (fun I _ => ((inst.boxes i).support.map fun pv =>
            pv.1 * sampleList inst rest (val I) (Function.update obs i pv.2)).sum) (insert i I₀) obs (fun I _ => hexp I)]
          rw [mixExpect_sum_list]
          have hm : ((inst.boxes i).support.map fun pv =>
              mixExpect inst pC rest (fun I _ => pv.1 * sampleList inst rest (val I) (Function.update obs i pv.2))
                (insert i I₀) obs) =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
                  (insert i I₀) obs) :=
            List.map_congr_left fun pv _ => mixExpect_smul inst pC rest pv.1 _ (insert i I₀) obs
          rw [hm]
        rw [hswap]
        have hm2 : ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
              (insert i I₀) obs) =
            ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
                (insert i I₀) (Function.update obs i pv.2)) :=
          List.map_congr_left fun pv _ => by
            rw [mixExpect_congr_unused_obs inst pC rest _ (insert i I₀) obs (Function.update obs i pv.2)]
        rw [hm2]
      simp only [mixExpect]
      rw [hcongr_1, hterm2]
      rw [← mixExpect_eq_sampleList inst pC val hunused rest hnd.2 I₀ hdisj_r obs]
      have hm3 : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest val (insert i I₀) (Function.update obs i pv.2)) =
          ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest (fun I _ => sampleList inst rest (val I) (Function.update obs i pv.2))
              (insert i I₀) (Function.update obs i pv.2)) :=
        List.map_congr_left fun pv _ => by
          rw [mixExpect_eq_sampleList inst pC val hunused rest hnd.2 (insert i I₀) hdisj_ins (Function.update obs i pv.2)]
      rw [hm3]

/-- Marginal probability that box `i` meets threshold `t` under the Bernoulli commitment mixture. -/
def yCommit {n : ℕ} (inst : Instance n) (pC σ : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  pC i * (if t ≤ (inst.boxes i).mean then 1 else 0) +
    (1 - pC i) * ((inst.boxes i).support.map fun pv =>
      pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)).sum

theorem yCommit_le_one {n : ℕ} (inst : Instance n) (pC σ : Fin n → ℝ)
    (hpC : ∀ i, 0 ≤ pC i ∧ pC i ≤ 1) (t : ℝ) (i : Fin n) :
    0 ≤ yCommit inst pC σ t i ∧ yCommit inst pC σ t i ≤ 1 := by
  have hpi := hpC i
  have hm0 : (0 : ℝ) ≤ if t ≤ (inst.boxes i).mean then 1 else 0 := by split_ifs <;> norm_num
  have hm1 : (if t ≤ (inst.boxes i).mean then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hs0 : 0 ≤ ((inst.boxes i).support.map fun pv =>
      pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)).sum := by
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨pv, hpv, rfl⟩
    apply mul_nonneg ((inst.boxes i).prob_nonneg pv hpv)
    split_ifs <;> norm_num
  have hs1 : ((inst.boxes i).support.map fun pv =>
      pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)).sum ≤ 1 := by
    have hm : ((inst.boxes i).support.map fun pv =>
        pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum ≤
        ((inst.boxes i).support.map Prod.fst).sum := by
      apply list_sum_map_le
      intro pv hpv
      by_cases h : t ≤ Box.clippedCap (σ i) pv.2
      · simp [h]
      · simp [h, (inst.boxes i).prob_nonneg pv hpv]
    rwa [(inst.boxes i).prob_sum] at hm
  unfold yCommit
  constructor
  · exact add_nonneg (mul_nonneg hpi.1 hm0) (mul_nonneg (sub_nonneg.mpr hpi.2) hs0)
  · calc pC i * (if t ≤ (inst.boxes i).mean then 1 else 0) +
          (1 - pC i) * ((inst.boxes i).support.map fun pv =>
            pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)).sum
        ≤ pC i * 1 + (1 - pC i) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hpi.1) (mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hpi.2))
      _ = 1 := by ring

theorem mixExpect_layer_eq_bernMin2 {n : ℕ} (inst : Instance n) (pC σ : Fin n → ℝ) (t : ℝ) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ (I₀ : Finset (Fin n)), (∀ i ∈ L, i ∉ I₀) →
      ∀ (s : ℕ) (obs : Fin n → ℝ),
      mixExpect inst pC L
        (fun I ω => ((min 2 (s + ((L.toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
          ((I \ I₀).filter fun i => t ≤ Box.clippedCap (σ i) (ω i)).card) : ℕ) : ℝ))
        I₀ obs =
      bernMin2 s (L.map fun i => yCommit inst pC σ t i)
  | [], _, _I₀, _, s, _obs => by simp [mixExpect, bernMin2, List.toFinset_nil, Finset.empty_sdiff]
  | i :: rest, hnd, I₀, hdisj, s, obs => by
      simp only [List.nodup_cons] at hnd
      have hdisj_r : ∀ j ∈ rest, j ∉ I₀ := fun j hj => hdisj j (List.mem_cons_of_mem _ hj)
      have hdisj_ins : ∀ j ∈ rest, j ∉ insert i I₀ := by
        intro j hj hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hnd.1 hj
        · exact hdisj_r j hj hmem'
      have hbr1 : mixExpect inst pC rest
          (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
            ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ)) I₀ obs =
          if t ≤ (inst.boxes i).mean then
            bernMin2 (s + 1) (rest.map fun k => yCommit inst pC σ t k)
          else
            bernMin2 s (rest.map fun k => yCommit inst pC σ t k) := by
        have hc : mixExpect inst pC rest
            (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
              ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ)) I₀ obs =
            mixExpect inst pC rest
              (fun I ω => ((min 2 ((s + (if t ≤ (inst.boxes i).mean then 1 else 0)) +
                ((rest.toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
                ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ)) I₀ obs := by
          apply mixExpect_congr_eq_on
          intro I _ _ hIsub _
          have hiI : i ∉ I := by
            intro hm
            rcases Finset.mem_union.mp (hIsub hm) with h0 | hr
            · exact hdisj i (by simp) h0
            · exact hnd.1 (List.mem_toFinset.mp hr)
          have hsdiff : (i :: rest).toFinset \ I = insert i (rest.toFinset \ I) := by
            ext x
            simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxr, hxI⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxr, hxI⟩
            · rintro (rfl | ⟨hxr, hxI⟩)
              · exact ⟨Or.inl rfl, hiI⟩
              · exact ⟨Or.inr hxr, hxI⟩
          have hi_not_rest : i ∉ rest.toFinset \ I := fun h => hnd.1 (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)
          rw [hsdiff, Finset.filter_insert]
          by_cases hm : t ≤ (inst.boxes i).mean
          · simp only [hm, ↓reduceIte,
              Finset.card_insert_of_notMem (fun h => hi_not_rest (Finset.mem_filter.mp h).1)]
            exact congrArg (fun x : ℕ => ((min 2 x : ℕ) : ℝ)) (by omega)
          · simp only [hm, ↓reduceIte, add_zero]
        rw [hc]
        by_cases hm : t ≤ (inst.boxes i).mean
        · simp only [hm, ↓reduceIte]
          exact mixExpect_layer_eq_bernMin2 inst pC σ t rest hnd.2 I₀ hdisj_r (s + 1) obs
        · simp only [hm, ↓reduceIte, add_zero]
          exact mixExpect_layer_eq_bernMin2 inst pC σ t rest hnd.2 I₀ hdisj_r s obs
      have hbr2 : ∀ pv ∈ (inst.boxes i).support,
          mixExpect inst pC rest
            (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
              ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ))
            (insert i I₀) (Function.update obs i pv.2) =
          if t ≤ Box.clippedCap (σ i) pv.2 then
            bernMin2 (s + 1) (rest.map fun k => yCommit inst pC σ t k)
          else
            bernMin2 s (rest.map fun k => yCommit inst pC σ t k) := by
        intro pv _
        have hc : mixExpect inst pC rest
            (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
              ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ))
            (insert i I₀) (Function.update obs i pv.2) =
            mixExpect inst pC rest
              (fun I ω => ((min 2 ((s + (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)) +
                ((rest.toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
                ((I \ insert i I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ))
              (insert i I₀) (Function.update obs i pv.2) := by
          apply mixExpect_congr_eq_on
          intro I ω hIsub _ hω
          have hiI : i ∈ I := hIsub (Finset.mem_insert_self _ _)
          have hωi : ω i = pv.2 := by simpa using hω i hnd.1
          have hsdiff : (i :: rest).toFinset \ I = rest.toFinset \ I := by
            ext x
            simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxr, hxI⟩
              · exact False.elim (hxI hiI)
              · exact ⟨hxr, hxI⟩
            · rintro ⟨hxr, hxI⟩
              exact ⟨Or.inr hxr, hxI⟩
          have hsdiff2 : I \ I₀ = insert i (I \ insert i I₀) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hxI, hx0⟩
              by_cases hxi : x = i
              · exact Or.inl hxi
              · exact Or.inr ⟨hxI, fun h => h.elim hxi hx0⟩
            · rintro (hxi | ⟨hxI, hx_not⟩)
              · subst hxi; exact ⟨hiI, hdisj _ (by simp)⟩
              · exact ⟨hxI, fun hx0 => hx_not (Or.inr hx0)⟩
          have hi_not_er : i ∉ I \ insert i I₀ := by simp
          rw [hsdiff, hsdiff2, Finset.filter_insert, hωi]
          by_cases hm : t ≤ Box.clippedCap (σ i) pv.2
          · simp only [hm, ↓reduceIte,
              Finset.card_insert_of_notMem (fun h => hi_not_er (Finset.mem_filter.mp h).1)]
            exact congrArg (fun x : ℕ => ((min 2 x : ℕ) : ℝ)) (by omega)
          · simp only [hm, ↓reduceIte, add_zero]
        rw [hc]
        by_cases hm : t ≤ Box.clippedCap (σ i) pv.2
        · simp only [hm, ↓reduceIte]
          exact mixExpect_layer_eq_bernMin2 inst pC σ t rest hnd.2 (insert i I₀) hdisj_ins (s + 1)
            (Function.update obs i pv.2)
        · simp only [hm, ↓reduceIte, add_zero]
          exact mixExpect_layer_eq_bernMin2 inst pC σ t rest hnd.2 (insert i I₀) hdisj_ins s
            (Function.update obs i pv.2)
      conv_lhs => simp only [mixExpect]
      rw [hbr1]
      have hmap2 : ((inst.boxes i).support.map fun pv =>
          pv.1 * mixExpect inst pC rest
            (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
              ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ))
            (insert i I₀) (Function.update obs i pv.2)).sum =
          (1 - ((inst.boxes i).support.map fun pv =>
            pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum) *
            bernMin2 s (rest.map fun k => yCommit inst pC σ t k) +
          ((inst.boxes i).support.map fun pv =>
            pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum *
            bernMin2 (s + 1) (rest.map fun k => yCommit inst pC σ t k) := by
        have hm : ((inst.boxes i).support.map fun pv =>
            pv.1 * mixExpect inst pC rest
              (fun I ω => ((min 2 (s + (((i :: rest).toFinset \ I).filter fun j => t ≤ (inst.boxes j).mean).card +
                ((I \ I₀).filter fun k => t ≤ Box.clippedCap (σ k) (ω k)).card) : ℕ) : ℝ))
              (insert i I₀) (Function.update obs i pv.2)) =
            ((inst.boxes i).support.map fun pv =>
              pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then
                bernMin2 (s + 1) (rest.map fun k => yCommit inst pC σ t k)
              else bernMin2 s (rest.map fun k => yCommit inst pC σ t k))) :=
          List.map_congr_left fun pv hpv => by rw [hbr2 pv hpv]
        rw [hm]
        set B0 := bernMin2 s (rest.map fun k => yCommit inst pC σ t k)
        set B1 := bernMin2 (s + 1) (rest.map fun k => yCommit inst pC σ t k)
        have hsplit : ∀ L : List (ℝ × ℝ),
            (L.map fun pv => pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then B1 else B0)).sum =
            ((L.map Prod.fst).sum - (L.map fun pv =>
              pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum) * B0 +
            (L.map fun pv =>
              pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum * B1 := by
          intro L
          induction L with
          | nil => simp
          | cons a r ihr =>
              simp only [List.map_cons, List.sum_cons, ihr]
              by_cases h : t ≤ Box.clippedCap (σ i) a.2
              · simp [h]; ring
              · simp [h]; ring
        rw [hsplit, (inst.boxes i).prob_sum]
      rw [hmap2]
      conv_rhs => simp only [List.map_cons, bernMin2]
      have hyi : yCommit inst pC σ t i =
          pC i * (if t ≤ (inst.boxes i).mean then (1 : ℝ) else 0) +
          (1 - pC i) * ((inst.boxes i).support.map fun pv =>
            pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then (1 : ℝ) else 0)).sum := rfl
      rw [hyi]
      by_cases hm : t ≤ (inst.boxes i).mean <;> simp only [hm, ↓reduceIte] <;> ring

/-- Universal `1 - 2e^{-2}` lower bound for committing policies (and hence `O_1`, `O_2`) at `k = h = 2`. -/
theorem committing_ge_one_sub_two_exp_neg_two {n : ℕ} (inst : Instance n)
    (hk2 : inst.k = 2) (hhk : inst.h = inst.k) :
    ∃ I : Finset (Fin n), ∃ π : Policy n inst.k inst.h Finset.univ,
      IsCommitting I π ∧ (1 - 2 * Real.exp (-2)) * optV inst ≤ evalPolicy inst π (fun _ => 0) := by
  have hσ := fun i => exists_resVal (inst.boxes i)
  let σ : Fin n → ℝ := fun i => (hσ i).choose
  have hres : ∀ i, (inst.boxes i).HasResVal (σ i) := fun i => (hσ i).choose_spec
  obtain ⟨π_opt, hπ_opt⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
  have hopt_cap : optV inst ≤
      sampleList inst (List.finRange n) (fun ω =>
        let p := runPolicy π_opt ω
        ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean) (fun _ => 0) := by
    have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)]
      intro x; simp [List.mem_finRange]
    rw [← sampleList_perm inst hperm (Finset.nodup_toList _)]
    unfold optV
    rw [← hπ_opt, ← evalCapped_eq_sampleList inst σ π_opt (fun _ => 0)]
    exact evalPolicy_le_evalCapped inst σ hres π_opt
  let rawVals : List ℝ :=
    (List.finRange n).map (fun i => (inst.boxes i).mean) ++
    (List.finRange n).flatMap fun i =>
      (inst.boxes i).support.map fun pv => Box.clippedCap (σ i) pv.2
  let T' : List ℝ := rawVals.mergeSort (· ≤ ·)
  have hraw_nn : ∀ x ∈ rawVals, 0 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hs
    · rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
      exact (inst.boxes i).mean_nonneg
    · rcases List.mem_flatMap.mp hs with ⟨i, _, hi⟩
      rcases List.mem_map.mp hi with ⟨pv, _, rfl⟩
      exact le_max_left _ _
  have hpw : (0 :: T').Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        by_cases h : a ≤ b
        · simp [h]
        · have h' : b ≤ a := le_of_not_ge h; simp [h'])
      rawVals
    have hpwT : T'.Pairwise (· ≤ ·) := hp.imp (fun {a b} h => of_decide_eq_true h)
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpwT⟩
    exact hraw_nn x ((List.mergeSort_perm _ _).mem_iff.mp hx)
  let pC : Fin n → ℝ := fun i =>
    sampleList inst (List.finRange n) (fun ω => if i ∈ (runPolicy π_opt ω).2 then 1 else 0) (fun _ => 0)
  have hpC : ∀ i, 0 ≤ pC i ∧ pC i ≤ 1 := fun i =>
    sampleList_prob_range inst (List.finRange n) (fun ω => i ∈ (runPolicy π_opt ω).2) (fun _ => 0)
  let yOpt : ℝ → Fin n → ℝ := fun t i =>
    sampleList inst (List.finRange n) (fun ω =>
      let p := runPolicy π_opt ω
      if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then 1
      else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) (fun _ => 0)
  have hyOpt_range : ∀ t i, 0 ≤ yOpt t i ∧ yOpt t i ≤ 1 := by
    intro t i
    dsimp [yOpt]
    have hpt0 : ∀ ω : Fin n → ℝ, (0 : ℝ) ≤
        let p := runPolicy π_opt ω
        if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then 1
        else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0 := by
      intro ω; dsimp only; split_ifs <;> norm_num
    have hpt1 : ∀ ω : Fin n → ℝ,
        (let p := runPolicy π_opt ω
        if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then (1 : ℝ)
        else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) ≤ 1 := by
      intro ω; dsimp only; split_ifs <;> norm_num
    constructor
    · simpa [sampleList_const] using sampleList_mono inst (List.finRange n) hpt0 (fun _ => 0)
    · simpa [sampleList_const] using sampleList_mono inst (List.finRange n) hpt1 (fun _ => 0)
  have hyOpt_sum : ∀ t, ∑ i : Fin n, yOpt t i ≤ 2 := by
    intro t
    have hsum := sampleList_sum inst (List.finRange n) (Finset.univ : Finset (Fin n))
      (fun i ω =>
        let p := runPolicy π_opt ω
        if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then 1
        else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) (fun _ => 0)
    dsimp [yOpt]
    rw [← hsum]
    have hpt : ∀ ω : Fin n → ℝ,
        (∑ i : Fin n,
          let p := runPolicy π_opt ω
          if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then (1 : ℝ)
          else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) ≤ 2 := by
      intro ω
      let p := runPolicy π_opt ω
      have hp := runPolicy_spec π_opt ω
      have hle_ind : (∑ i : Fin n,
          if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then (1 : ℝ)
          else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) ≤
          ∑ i : Fin n, ((if i ∈ p.1 then (1 : ℝ) else 0) + (if i ∈ p.2 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h1 : i ∈ p.1
        · have h2 : i ∉ p.2 := Finset.disjoint_left.mp hp.1 h1
          by_cases ht : t ≤ Box.clippedCap (σ i) (ω i) <;> simp [h1, h2, ht]
        · by_cases h2 : i ∈ p.2
          · by_cases ht : t ≤ (inst.boxes i).mean <;> simp [h1, h2, ht]
          · simp [h1, h2]
      have hcard_eq : (∑ i : Fin n, ((if i ∈ p.1 then (1 : ℝ) else 0) + (if i ∈ p.2 then 1 else 0))) =
          ((p.1.card + p.2.card : ℕ) : ℝ) := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul]
      have h2k : ((p.1.card + p.2.card : ℕ) : ℝ) ≤ 2 := by
        have hp2 : (runPolicy π_opt ω).1.card + (runPolicy π_opt ω).2.card ≤ inst.k :=
          (runPolicy_spec π_opt ω).2.2.2
        exact_mod_cast hp2.trans_eq hk2
      exact hle_ind.trans (hcard_eq ▸ h2k)
    have hm := sampleList_mono inst (List.finRange n) hpt (fun _ => 0)
    simpa [sampleList_const] using hm
  have hyOpt_le_commit : ∀ t i, yOpt t i ≤ yCommit inst pC σ t i := by
    intro t i
    have hsplit : (fun ω =>
        let p := runPolicy π_opt ω
        if i ∈ p.1 ∧ t ≤ Box.clippedCap (σ i) (ω i) then (1 : ℝ)
        else if i ∈ p.2 ∧ t ≤ (inst.boxes i).mean then 1 else 0) =
        fun ω =>
          (if i ∈ (runPolicy π_opt ω).1 then (if t ≤ Box.clippedCap (σ i) (ω i) then 1 else 0) else 0) +
          (if i ∈ (runPolicy π_opt ω).2 then (if t ≤ (inst.boxes i).mean then 1 else 0) else 0) := by
      ext ω
      have hd := Finset.disjoint_left (s := (runPolicy π_opt ω).1) (t := (runPolicy π_opt ω).2)
      have hdisj := (runPolicy_spec π_opt ω).1
      by_cases h1 : i ∈ (runPolicy π_opt ω).1
      · have h2 : i ∉ (runPolicy π_opt ω).2 := Finset.disjoint_left.mp hdisj h1
        by_cases ht : t ≤ Box.clippedCap (σ i) (ω i) <;> simp [h1, h2, ht]
      · by_cases h2 : i ∈ (runPolicy π_opt ω).2
        · by_cases ht : t ≤ (inst.boxes i).mean <;> simp [h1, h2, ht]
        · simp [h1, h2]
    dsimp [yOpt, yCommit]
    rw [hsplit, sampleList_add]
    have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)]
      intro x; simp [List.mem_finRange]
    have hcap := sampleList_insp_cap_le inst π_opt (List.finRange n) (List.nodup_finRange n) hperm
      (fun _ => 0) i (Finset.mem_univ i) (fun v => if t ≤ Box.clippedCap (σ i) v then 1 else 0)
      (fun v => by split_ifs <;> norm_num)
    have hclosed : sampleList inst (List.finRange n)
        (fun ω => if i ∈ (runPolicy π_opt ω).2 then (if t ≤ (inst.boxes i).mean then (1 : ℝ) else 0) else 0) (fun _ => 0) =
        pC i * (if t ≤ (inst.boxes i).mean then 1 else 0) := by
      by_cases hm : t ≤ (inst.boxes i).mean
      · simp [hm, pC]
      · simp only [hm, ↓reduceIte, mul_zero]
        simp [sampleList_const]
    rw [hclosed]
    change sampleList inst (List.finRange n)
        (fun ω => if i ∈ (runPolicy π_opt ω).1 then
          (if t ≤ Box.clippedCap (σ i) (ω i) then 1 else 0) else 0) (fun _ => 0) ≤
        (1 - pC i) * ((inst.boxes i).support.map fun pv =>
          pv.1 * (if t ≤ Box.clippedCap (σ i) pv.2 then 1 else 0)).sum at hcap
    linarith
  -- Layer-cake upper bound on `optV inst`
  have hopt_layer : optV inst ≤
      ((layerIntervals (0 :: T')).map fun dt => dt.1 * (∑ i : Fin n, yOpt dt.2 i)).sum := by
    have hpt_supp : ∀ ω : Fin n → ℝ,
        (∀ i, ω i ∈ (inst.boxes i).support.map Prod.snd) →
        ∑ i ∈ (runPolicy π_opt ω).1, Box.clippedCap (σ i) (ω i) +
          ∑ j ∈ (runPolicy π_opt ω).2, (inst.boxes j).mean ≤
        ((layerIntervals (0 :: T')).map fun dt => dt.1 * ∑ i : Fin n,
          (if i ∈ (runPolicy π_opt ω).1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1
          else if i ∈ (runPolicy π_opt ω).2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0)).sum := by
      intro ω hωsupp
      let p := runPolicy π_opt ω
      have hp := runPolicy_spec π_opt ω
      let vals := p.1.toList.map (fun i => Box.clippedCap (σ i) (ω i)) ++
        p.2.toList.map (fun j => (inst.boxes j).mean)
      have hvals_mem : ∀ x ∈ vals, 0 ≤ x ∧ x ∈ (0 :: T') := by
        intro x hx
        have hpermT : rawVals.Perm T' := (List.mergeSort_perm _ _).symm
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
          refine ⟨le_max_left _ _, List.mem_cons_of_mem _ (hpermT.mem_iff.mp ?_)⟩
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          rcases List.mem_map.mp (hωsupp i) with ⟨pv, hpv, hpv_eq⟩
          exact List.mem_map.mpr ⟨pv, hpv, by rw [hpv_eq]⟩
        · rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
          refine ⟨(inst.boxes j).mean_nonneg, List.mem_cons_of_mem _ (hpermT.mem_iff.mp ?_)⟩
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hsum_le_top : ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean ≤
          topKSum 2 vals := by
        have hlen_le : vals.length ≤ 2 := by
          simp only [vals, List.length_append, List.length_map, Finset.length_toList]
          have hp2 : (runPolicy π_opt ω).1.card + (runPolicy π_opt ω).2.card ≤ inst.k :=
            (runPolicy_spec π_opt ω).2.2.2
          exact hp2.trans_eq hk2
        have htop_eq : vals.sum ≤ topKSum 2 vals := by
          have hall_gen : ∀ (L : List ℝ), L.sum = ∑ i : Fin L.length, L[i] := by
            intro L
            induction L with
            | nil => simp
            | cons a r ih =>
                rw [List.sum_cons, ih]
                symm
                exact Fin.sum_univ_succ (fun i : Fin (a :: r).length => (a :: r)[i])
          rw [hall_gen vals]
          exact topKSum_ge_subset 2 vals (by simpa using hlen_le)
        have hvals_sum : vals.sum = ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean := by
          simp only [vals, List.sum_append]
          congr 1
          · rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList p.1.val]; simp [Finset.toList]
          · rw [Finset.sum_eq_multiset_sum, ← Multiset.coe_toList p.2.val]; simp [Finset.toList]
        exact hvals_sum ▸ htop_eq
      rw [topKSum2_layer_cake hpw hvals_mem] at hsum_le_top
      refine hsum_le_top.trans ?_
      apply list_sum_map_le
      intro dt hdt
      apply mul_le_mul_of_nonneg_left _ (layerIntervals_nonneg (0 :: T') hpw dt hdt)
      have hmin_le : ((min 2 (vals.filter fun x => decide (dt.2 ≤ x)).length : ℕ) : ℝ) ≤
          ((vals.filter fun x => decide (dt.2 ≤ x)).length : ℝ) := by
        norm_cast; exact min_le_right _ _
      refine hmin_le.trans (le_of_eq ?_)
      have hcnt : ((vals.filter fun x => decide (dt.2 ≤ x)).length : ℝ) =
          ∑ i : Fin n,
            if i ∈ p.1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1
            else if i ∈ p.2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0 := by
        simp only [vals, List.filter_append, List.length_append, Nat.cast_add]
        have hfm : ∀ (L : List (Fin n)) (f : Fin n → ℝ),
            ((L.map f).filter fun x => decide (dt.2 ≤ x)).length =
              (L.filter fun i => decide (dt.2 ≤ f i)).length := by
          intro L f
          induction L with
          | nil => simp
          | cons a r ih =>
              simp only [List.map_cons, List.filter_cons]
              by_cases ha : dt.2 ≤ f a <;> simp [ha, ih]
        have hf1 : ((p.1.toList.map fun i => Box.clippedCap (σ i) (ω i)).filter fun x =>
            decide (dt.2 ≤ x)).length = (p.1.filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card := by
          rw [hfm]
          have hnd1 : (p.1.toList.filter fun i => decide (dt.2 ≤ Box.clippedCap (σ i) (ω i))).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd1]
          congr 1; ext i; simp
        have hf2 : ((p.2.toList.map fun j => (inst.boxes j).mean).filter fun x =>
            decide (dt.2 ≤ x)).length = (p.2.filter fun j => dt.2 ≤ (inst.boxes j).mean).card := by
          rw [hfm]
          have hnd2 : (p.2.toList.filter fun j => decide (dt.2 ≤ (inst.boxes j).mean)).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd2]
          congr 1; ext i; simp
        rw [hf1, hf2]
        have hsum_split : (∑ i : Fin n,
            if i ∈ p.1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then (1 : ℝ)
            else if i ∈ p.2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0) =
            (∑ i : Fin n, if i ∈ p.1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1 else 0) +
            (∑ i : Fin n, if i ∈ p.2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : i ∈ p.1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i)
          · have h2 : ¬ (i ∈ p.2 ∧ dt.2 ≤ (inst.boxes i).mean) := fun h =>
              Finset.disjoint_left.mp hp.1 h1.1 h.1
            simp [h1, h2]
          · simp [h1]
        rw [hsum_split]
        have hcard1 : (p.1.filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card =
            (Finset.univ.filter fun i : Fin n => i ∈ p.1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i)).card := by
          congr 1; ext i; simp
        have hcard2 : (p.2.filter fun j => dt.2 ≤ (inst.boxes j).mean).card =
            (Finset.univ.filter fun i : Fin n => i ∈ p.2 ∧ dt.2 ≤ (inst.boxes i).mean).card := by
          congr 1; ext i; simp
        rw [hcard1, hcard2, Finset.card_filter, Finset.card_filter]
        push_cast
        rfl
      exact hcnt
    -- Push support invariant through `sampleList`
    have hsample_supp : ∀ (L : List (Fin n)) (f g : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ),
        (∀ i ∉ L, obs i ∈ (inst.boxes i).support.map Prod.snd) →
        (∀ ω, (∀ i, ω i ∈ (inst.boxes i).support.map Prod.snd) → f ω ≤ g ω) →
        sampleList inst L f obs ≤ sampleList inst L g obs := by
      intro L f g obs hobs hfg
      induction L generalizing obs with
      | nil => exact hfg obs (fun i => hobs i (by simp))
      | cons i rest ih =>
          simp only [sampleList]
          apply list_sum_map_le
          intro pv hpv
          apply mul_le_mul_of_nonneg_left _ ((inst.boxes i).prob_nonneg pv hpv)
          apply ih
          · intro j hj
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact List.mem_map.mpr ⟨pv, hpv, rfl⟩
            · rw [Function.update_of_ne hji]
              exact hobs j (fun h => by
                rcases List.mem_cons.mp h with rfl | hjr
                · exact hji rfl
                · exact hj hjr)
    have hle_samp := hsample_supp (List.finRange n)
      (fun ω => let p := runPolicy π_opt ω
        ∑ i ∈ p.1, Box.clippedCap (σ i) (ω i) + ∑ j ∈ p.2, (inst.boxes j).mean)
      (fun ω => ((layerIntervals (0 :: T')).map fun dt => dt.1 * ∑ i : Fin n,
        (if i ∈ (runPolicy π_opt ω).1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1
        else if i ∈ (runPolicy π_opt ω).2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0)).sum)
      (fun _ => 0) (fun i hi => False.elim (hi (List.mem_finRange i))) hpt_supp
    have hrhs_eq : sampleList inst (List.finRange n)
        (fun ω => ((layerIntervals (0 :: T')).map fun dt => dt.1 * ∑ i : Fin n,
          (if i ∈ (runPolicy π_opt ω).1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1
          else if i ∈ (runPolicy π_opt ω).2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0)).sum)
        (fun _ => 0) =
        ((layerIntervals (0 :: T')).map fun dt => dt.1 * (∑ i : Fin n, yOpt dt.2 i)).sum := by
      have hlist : ∀ (I : List (ℝ × ℝ)),
          sampleList inst (List.finRange n)
            (fun ω => (I.map fun dt => dt.1 * ∑ i : Fin n,
              (if i ∈ (runPolicy π_opt ω).1 ∧ dt.2 ≤ Box.clippedCap (σ i) (ω i) then 1
              else if i ∈ (runPolicy π_opt ω).2 ∧ dt.2 ≤ (inst.boxes i).mean then 1 else 0)).sum)
            (fun _ => 0) =
          (I.map fun dt => dt.1 * (∑ i : Fin n, yOpt dt.2 i)).sum := by
        intro I
        induction I with
        | nil => simp [sampleList_const]
        | cons dt rest ih =>
            simp only [List.map_cons, List.sum_cons, sampleList_add, sampleList_smul, ih]
            congr 1
            congr 1
            rw [← sampleList_sum]
      exact hlist (layerIntervals (0 :: T'))
    exact hopt_cap.trans (hle_samp.trans_eq hrhs_eq)
  -- Layer-cake lower bound for `mixExpect`
  let gI : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun I ω =>
    topKSum 2 ((Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) ++
      I.toList.map fun i => Box.clippedCap (σ i) (ω i))
  have hunused_gI : ∀ I j, j ∉ I → ∀ ω v, gI I (Function.update ω j v) = gI I ω := by
    intro I j hj ω v
    dsimp [gI]
    congr 2
    apply List.map_congr_left
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ Finset.mem_toList.mp hi)
    rw [Function.update_of_ne hij]
  have hmix_ge : ((layerIntervals (0 :: T')).map fun dt =>
        dt.1 * bernMin2 0 ((List.finRange n).map fun i => yCommit inst pC σ dt.2 i)).sum =
      mixExpect inst pC (List.finRange n) (fun I _ => sampleList inst (List.finRange n) (gI I) (fun _ => 0))
        ∅ (fun _ => 0) := by
    have hmix_congr_supp : ∀ (L : List (Fin n)) (f g : Finset (Fin n) → (Fin n → ℝ) → ℝ)
        (I₀ : Finset (Fin n)) (obs : Fin n → ℝ),
        (∀ i ∈ I₀, obs i ∈ (inst.boxes i).support.map Prod.snd) →
        (∀ J ω, I₀ ⊆ J → J ⊆ I₀ ∪ L.toFinset →
          (∀ i ∈ J, ω i ∈ (inst.boxes i).support.map Prod.snd) → f J ω = g J ω) →
        mixExpect inst pC L f I₀ obs = mixExpect inst pC L g I₀ obs := by
      intro L
      induction L with
      | nil =>
          intro f g I₀ obs hobs heq
          exact heq I₀ obs Subset.rfl (by simp) hobs
      | cons i rest ih =>
          intro f g I₀ obs hobs heq
          simp only [mixExpect]
          have h1 : mixExpect inst pC rest f I₀ obs = mixExpect inst pC rest g I₀ obs := by
            apply ih f g I₀ obs hobs
            intro J ω hJI hJsub hω
            exact heq J ω hJI (hJsub.trans (Finset.union_subset_union_right (by simp))) hω
          have hmap : ((inst.boxes i).support.map fun pv =>
              pv.1 * mixExpect inst pC rest f (insert i I₀) (Function.update obs i pv.2)) =
              ((inst.boxes i).support.map fun pv =>
                pv.1 * mixExpect inst pC rest g (insert i I₀) (Function.update obs i pv.2)) := by
            apply List.map_congr_left
            intro pv hpv
            congr 1
            apply ih f g (insert i I₀) (Function.update obs i pv.2)
            · intro j hj
              by_cases hji : j = i
              · subst hji; simp only [Function.update_self]; exact List.mem_map.mpr ⟨pv, hpv, rfl⟩
              · rw [Function.update_of_ne hji]
                exact hobs j ((Finset.mem_insert.mp hj).resolve_left hji)
            · intro J ω hJI hJsub hω
              apply heq J ω (Subset.trans (Finset.subset_insert _ _) hJI) _ hω
              intro x hx
              rcases Finset.mem_union.mp (hJsub hx) with hxi | hxr
              · rcases Finset.mem_insert.mp hxi with rfl | hx0
                · simp
                · exact Finset.mem_union_left _ hx0
              · simp only [List.mem_toFinset] at hxr
                exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hxr))
          rw [h1, hmap]
    have hlayer_gI : mixExpect inst pC (List.finRange n) gI ∅ (fun _ => 0) =
        mixExpect inst pC (List.finRange n) (fun I ω =>
          ((layerIntervals (0 :: T')).map fun dt => dt.1 *
            ((min 2 (0 + (((List.finRange n).toFinset \ I).filter fun j => dt.2 ≤ (inst.boxes j).mean).card +
              ((I \ ∅).filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card) : ℕ) : ℝ)).sum)
          ∅ (fun _ => 0) := by
      apply hmix_congr_supp _ _ _ _ _ (by simp)
      intro I ω _ _ hωsupp
      dsimp [gI]
      let vals := (Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) ++
        I.toList.map (fun i => Box.clippedCap (σ i) (ω i))
      have hvals_mem : ∀ x ∈ vals, 0 ≤ x ∧ x ∈ (0 :: T') := by
        intro x hx
        have hpermT : rawVals.Perm T' := (List.mergeSort_perm _ _).symm
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
          refine ⟨(inst.boxes j).mean_nonneg, List.mem_cons_of_mem _ (hpermT.mem_iff.mp ?_)⟩
          exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        · rcases List.mem_map.mp h2 with ⟨i, hiI, rfl⟩
          refine ⟨le_max_left _ _, List.mem_cons_of_mem _ (hpermT.mem_iff.mp ?_)⟩
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          rcases List.mem_map.mp (hωsupp i (Finset.mem_toList.mp hiI)) with ⟨pv, hpv, hpv_eq⟩
          exact List.mem_map.mpr ⟨pv, hpv, by rw [hpv_eq]⟩
      rw [topKSum2_layer_cake hpw hvals_mem]
      congr 1
      apply List.map_congr_left
      intro dt _
      congr 2
      have hfin_univ : (List.finRange n).toFinset = Finset.univ := by
        ext x; simp
      rw [hfin_univ, Finset.sdiff_empty, zero_add]
      have hf1 : ((Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) |>.filter
          fun x => decide (dt.2 ≤ x)).length =
          ((Finset.univ \ I).filter fun j => dt.2 ≤ (inst.boxes j).mean).card := by
        have heq : ((Finset.univ \ I).filter fun j => dt.2 ≤ (inst.boxes j).mean).card =
            ((Finset.univ \ I).toList.filter fun j => decide (dt.2 ≤ (inst.boxes j).mean)).length := by
          have hnd1 : ((Finset.univ \ I).toList.filter fun j => decide (dt.2 ≤ (inst.boxes j).mean)).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd1]
          congr 1; ext j; simp
        rw [heq]
        clear heq hωsupp hvals_mem
        induction (Finset.univ \ I).toList with
        | nil => simp
        | cons a r ih =>
            simp only [List.map_cons, List.filter_cons]
            by_cases ha : dt.2 ≤ (inst.boxes a).mean
            · simp [ha, ih]
            · simp [ha, ih]
      have hf2 : (I.toList.map (fun i => Box.clippedCap (σ i) (ω i)) |>.filter
          fun x => decide (dt.2 ≤ x)).length =
          (I.filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card := by
        have heq : (I.filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card =
            (I.toList.filter fun i => decide (dt.2 ≤ Box.clippedCap (σ i) (ω i))).length := by
          have hnd2 : (I.toList.filter fun i => decide (dt.2 ≤ Box.clippedCap (σ i) (ω i))).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd2]
          congr 1; ext i; simp
        rw [heq]
        clear heq hωsupp hvals_mem hf1
        induction I.toList with
        | nil => simp
        | cons a r ih =>
            simp only [List.map_cons, List.filter_cons]
            by_cases ha : dt.2 ≤ Box.clippedCap (σ a) (ω a)
            · simp [ha, ih]
            · simp [ha, ih]
      change min 2 (((Finset.univ \ I).toList.map (fun j => (inst.boxes j).mean) ++
          I.toList.map fun i => Box.clippedCap (σ i) (ω i)).filter fun x => decide (dt.2 ≤ x)).length =
        min 2 (((Finset.univ \ I).filter fun j => dt.2 ≤ (inst.boxes j).mean).card +
          (I.filter fun i => dt.2 ≤ Box.clippedCap (σ i) (ω i)).card)
      rw [List.filter_append, List.length_append, hf1, hf2]
    rw [← mixExpect_eq_sampleList inst pC gI hunused_gI (List.finRange n) (List.nodup_finRange n)
      ∅ (by simp) (fun _ => 0), hlayer_gI, mixExpect_sum_list]
    congr 1
    apply List.map_congr_left
    intro dt _
    rw [mixExpect_smul, mixExpect_layer_eq_bernMin2 inst pC σ dt.2 (List.finRange n)
      (List.nodup_finRange n) ∅ (by simp) 0 (fun _ => 0)]
  -- Compare each layer `dt` via `correlation_gap_two` and `bernMin2_mono`
  have hlayer_le : (1 - 2 * Real.exp (-2)) * optV inst ≤
      mixExpect inst pC (List.finRange n) (fun I _ => sampleList inst (List.finRange n) (gI I) (fun _ => 0))
        ∅ (fun _ => 0) := by
    rw [← hmix_ge]
    have hmul_sum_gen : ∀ (c : ℝ) (L : List (ℝ × ℝ)) (f : ℝ → ℝ),
        c * (L.map fun dt => dt.1 * f dt.2).sum = (L.map fun dt => dt.1 * (c * f dt.2)).sum := by
      intro c L f
      induction L with
      | nil => simp
      | cons dt r ih => simp only [List.map_cons, List.sum_cons]; rw [mul_add, ih]; ring
    have hmul_sum := hmul_sum_gen (1 - 2 * Real.exp (-2)) (layerIntervals (0 :: T'))
      (fun t => ∑ i : Fin n, yOpt t i)
    have hopt_mul : (1 - 2 * Real.exp (-2)) * optV inst ≤
        ((layerIntervals (0 :: T')).map fun dt => dt.1 * ((1 - 2 * Real.exp (-2)) * ∑ i : Fin n, yOpt dt.2 i)).sum := by
      rw [← hmul_sum]
      have hconst_pos : 0 ≤ 1 - 2 * Real.exp (-2) := by
        have h2e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have heq : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
        rw [heq]
        have hinv : (Real.exp 2)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
          linarith
        linarith
      exact mul_le_mul_of_nonneg_left hopt_layer hconst_pos
    refine hopt_mul.trans ?_
    apply list_sum_map_le
    intro dt hdt
    apply mul_le_mul_of_nonneg_left _ (layerIntervals_nonneg (0 :: T') hpw dt hdt)
    have hcg := correlation_gap_two n (yOpt dt.2) (hyOpt_range dt.2) (hyOpt_sum dt.2)
    rw [← bernMin2_zero_fin n (yOpt dt.2)] at hcg
    have hmono : bernMin2 0 ((List.finRange n).map (yOpt dt.2)) ≤
        bernMin2 0 ((List.finRange n).map (yCommit inst pC σ dt.2)) := by
      apply bernMin2_mono
      · intro idx hidx
        simp only [List.length_map, List.length_finRange] at hidx
        simp only [List.getElem_map, List.getElem_finRange]
        exact ⟨(hyOpt_range dt.2 ⟨idx, hidx⟩).1, hyOpt_le_commit dt.2 ⟨idx, hidx⟩,
          (yCommit_le_one inst pC σ hpC dt.2 ⟨idx, hidx⟩).2⟩
      · simp
    exact hcg.trans hmono
  -- Extract a winning deterministic subset `I` and realize it with `weitzmanCommitPolicy`
  obtain ⟨I, hI⟩ := exists_of_mixExpect_le inst pC hpC (List.finRange n) (List.nodup_finRange n)
    (fun J => sampleList inst (List.finRange n) (gI J) (fun _ => 0))
    ((1 - 2 * Real.exp (-2)) * optV inst) (fun _ => 0) hlayer_le
  let ord := I.toList.mergeSort (fun a b => decide (σ b ≤ σ a))
  have hord_pw : List.Pairwise (fun a b => σ b ≤ σ a) ord := by
    dsimp only [ord]
    have hp := List.pairwise_mergeSort (le := fun a b : Fin n => decide (σ b ≤ σ a))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        by_cases h : σ b ≤ σ a
        · simp [h]
        · have h' : σ a ≤ σ b := le_of_not_ge h; simp [h'])
      I.toList
    exact hp.imp (fun {a b} h => of_decide_eq_true h)
  have hord_not : ∀ j ∈ Finset.univ \ I, j ∉ ord := by
    intro j hj hmem
    dsimp only [ord] at hmem
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList] at hmem
    exact (Finset.mem_sdiff.mp hj).2 hmem
  have hord_mem : ∀ i ∈ I, i ∈ ord := by
    intro i hi
    dsimp only [ord]
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    exact hi
  let π := weitzmanCommitPolicy inst hhk I σ ord Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hπ_spec := weitzmanCommitPolicy_isCommitting_and_singleOrder inst hhk I σ ord hord_not
    Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hπ_ge : sampleList inst (Finset.univ ∩ I).toList (fun ω =>
      topKSum inst.k
        (((Finset.univ \ Finset.univ).toList.map (fun _ => (0 : ℝ)) ++
            (Finset.univ \ I).toList.map fun j => (inst.boxes j).mean) ++
          ((Finset.univ ∩ I).toList.map fun i => Box.clippedCap (σ i) (ω i)))) (fun _ => 0) ≤
      evalPolicy inst π (fun _ => 0) :=
    weitzmanCommitPolicy_ge_sampleList inst hhk I σ hres ord hord_pw hord_mem
      Finset.univ (Finset.subset_univ _) (fun _ => 0)
  have hsample_append_unused : ∀ (L₁ L₂ : List (Fin n)) (f : (Fin n → ℝ) → ℝ) (obs : Fin n → ℝ),
      (∀ j ∈ L₂, ∀ ω v, f (Function.update ω j v) = f ω) →
      sampleList inst (L₁ ++ L₂) f obs = sampleList inst L₁ f obs := by
    intro L₁ L₂ f obs hun
    induction L₁ generalizing obs with
    | nil => simp only [List.nil_append, sampleList]; exact sampleList_congr_unused inst L₂ f obs hun
    | cons i rest ih =>
        simp only [List.cons_append, sampleList]; congr 1
        apply List.map_congr_left; intro pv _; rw [ih]
  have hperm_fin : (List.finRange n).Perm (I.toList ++ (Finset.univ \ I).toList) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun x hx1 y hx2 hxy => by
          subst hxy; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx2)).2 (Finset.mem_toList.mp hx1)⟩)]
    intro x
    simp only [List.mem_finRange, List.mem_append, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hI_eq : sampleList inst I.toList (gI I) (fun _ => 0) =
      sampleList inst (List.finRange n) (gI I) (fun _ => 0) := by
    rw [sampleList_perm inst hperm_fin (List.nodup_finRange n),
      hsample_append_unused _ _ _ _ (fun j hj => hunused_gI I j (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2)]
  have hπ_sim : sampleList inst I.toList (gI I) (fun _ => 0) ≤ evalPolicy inst π (fun _ => 0) := by
    simpa [gI, hk2, Finset.sdiff_self, Finset.toList_empty, Finset.univ_inter] using hπ_ge
  exact ⟨I, π, hπ_spec.1, hI.trans (hI_eq.symm.trans_le hπ_sim)⟩

/-- At `k = h = 2`, both `O_1` and `O_2` achieve at least `(1 - 2e^{-2}) optV`. -/
theorem orders_ge_one_sub_two_exp_neg_two {n : ℕ} (inst : Instance n)
    (hk2 : inst.k = 2) (hhk : inst.h = inst.k) :
    (∃ ord : List (Fin n), ∃ π : Policy n inst.k inst.h Finset.univ,
      IsSingleOrder ord π ∧ (1 - 2 * Real.exp (-2)) * optV inst ≤ evalPolicy inst π (fun _ => 0)) ∧
    (∃ ord₁ ord₂ : List (Fin n), ∃ π : Policy n inst.k inst.h Finset.univ,
      IsTwoOrder ord₁ ord₂ π ∧ (1 - 2 * Real.exp (-2)) * optV inst ≤ evalPolicy inst π (fun _ => 0)) := by
  obtain ⟨I, πc, hcomm, hle⟩ := committing_ge_one_sub_two_exp_neg_two inst hk2 hhk
  obtain ⟨ord, πo, hord, hle_o⟩ := committing_le_O1 inst hhk I πc hcomm
  have htwo : IsTwoOrder ord ord πo := by unfold IsTwoOrder; exact Or.inl hord
  exact ⟨⟨ord, πo, hord, hle.trans hle_o⟩, ⟨ord, ord, πo, htwo, hle.trans hle_o⟩⟩

/-- Pulling a zero-cost box `s` to the front preserves expected value and order constraints. -/
theorem evalPolicy_cast {n : ℕ} (inst : Instance n) {U V : Finset (Fin n)} (hUV : U = V)
    (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ) :
    evalPolicy inst (hUV ▸ π) obs = evalPolicy inst π obs := by
  subst hUV; rfl

theorem firstLive_filter_ne {n : ℕ} (s : Fin n) (ord : List (Fin n)) (U : Finset (Fin n))
    (hs : s ∉ U) : firstLive (ord.filter (· ≠ s)) U = firstLive ord U := by
  induction ord with
  | nil => simp [firstLive]
  | cons a r ih =>
      simp only [List.filter_cons]
      by_cases has : a = s
      · subst has
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        unfold firstLive at ih ⊢
        rw [List.find?_cons]
        have hfalse : decide (a ∈ U) = false := decide_eq_false hs
        rw [hfalse]
        exact ih
      · simp only [ne_eq, has, not_false_eq_true, decide_true, ↓reduceIte]
        unfold firstLive at ih ⊢
        rw [List.find?_cons, List.find?_cons]
        by_cases haU : a ∈ U
        · have htrue : decide (a ∈ U) = true := decide_eq_true haU
          rw [htrue]
        · have hfalse : decide (a ∈ U) = false := decide_eq_false haU
          rw [hfalse]
          exact ih

theorem firstLive_erase_ne {n : ℕ} (s i : Fin n) (his : i ≠ s) (ord : List (Fin n))
    (U : Finset (Fin n)) (hfl : firstLive ord U = some i) :
    firstLive (ord.filter (· ≠ s)) (U.erase s) = some i := by
  induction ord with
  | nil => simp [firstLive] at hfl
  | cons a r ih =>
      unfold firstLive at hfl
      rw [List.find?_cons] at hfl
      simp only [List.filter_cons]
      by_cases haU : a ∈ U
      · have htrue : decide (a ∈ U) = true := decide_eq_true haU
        rw [htrue] at hfl
        simp only [Option.some.injEq] at hfl
        subst hfl
        simp only [ne_eq, his, not_false_eq_true, decide_true, ↓reduceIte]
        unfold firstLive
        rw [List.find?_cons]
        have ha_er : decide (a ∈ U.erase s) = true := decide_eq_true (Finset.mem_erase.mpr ⟨his, haU⟩)
        rw [ha_er]
      · have hfalse : decide (a ∈ U) = false := decide_eq_false haU
        rw [hfalse] at hfl
        dsimp only at hfl
        by_cases has : a = s
        · subst has
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih hfl
        · have ha_er : decide (a ∈ U.erase s) = false :=
            decide_eq_false (fun h => haU (Finset.erase_subset _ _ h))
          simp only [ne_eq, has, not_false_eq_true, decide_true, ↓reduceIte]
          unfold firstLive
          rw [List.find?_cons, ha_er]
          exact ih hfl

theorem isSingleOrder_cast {n k h : ℕ} {ord : List (Fin n)} {U V : Finset (Fin n)} (hUV : U = V)
    {π : Policy n k h U} : IsSingleOrder ord (hUV ▸ π) ↔ IsSingleOrder ord π := by
  subst hUV; rfl

theorem isTwoOrder_cast {n k h : ℕ} {ord₁ ord₂ : List (Fin n)} {U V : Finset (Fin n)}
    (hUV : U = V) {π : Policy n k h U} :
    IsTwoOrder ord₁ ord₂ (hUV ▸ π) ↔ IsTwoOrder ord₁ ord₂ π := by
  subst hUV; rfl

theorem isMenuOrders_cast {n k h r : ℕ} {ords : Fin r → List (Fin n)} {U V : Finset (Fin n)}
    (hUV : U = V) {π : Policy n k h U} :
    IsMenuOrders ords (hUV ▸ π) ↔ IsMenuOrders ords π := by
  subst hUV; rfl

theorem isSingleOrder_filter_ne {n k h : ℕ} (s : Fin n) (ord : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U), s ∉ U →
      IsSingleOrder ord π → IsSingleOrder (ord.filter (· ≠ s)) π
  | _, .stop _ _ _ _ _ _, _, _ => trivial
  | U, .inspect _i _hi cont, hsU, ⟨hfl, hcont⟩ =>
      ⟨(firstLive_filter_ne s ord U hsU).trans hfl,
        fun v => isSingleOrder_filter_ne s ord (cont v) (fun h => hsU (Finset.erase_subset _ _ h)) (hcont v)⟩

theorem isTwoOrder_filter_ne {n k h : ℕ} (s : Fin n) (ord₁ ord₂ : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U), s ∉ U →
      IsTwoOrder ord₁ ord₂ π → IsTwoOrder (ord₁.filter (· ≠ s)) (ord₂.filter (· ≠ s)) π
  | U, .stop _ _ _ _ _ _, hsU, hπ => by
      unfold IsTwoOrder at hπ ⊢
      rcases hπ with h2 | _
      · exact Or.inl (isSingleOrder_filter_ne s ord₂ _ hsU h2)
      · exact Or.inr trivial
  | U, .inspect i hi cont, hsU, hπ => by
      unfold IsTwoOrder at hπ ⊢
      rcases hπ with h2 | h1
      · exact Or.inl (isSingleOrder_filter_ne s ord₂ (.inspect i hi cont) hsU h2)
      · exact Or.inr ⟨(firstLive_filter_ne s ord₁ U hsU).trans h1.1,
          fun v => isTwoOrder_filter_ne s ord₁ ord₂ (cont v)
            (fun h => hsU (Finset.erase_subset _ _ h)) (h1.2 v)⟩

theorem isMenuOrders_filter_ne {n k h r : ℕ} (s : Fin n) (ords : Fin r → List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U), s ∉ U →
      IsMenuOrders ords π → IsMenuOrders (fun j => (ords j).filter (· ≠ s)) π
  | _, .stop _ _ _ _ _ _, _, _ => trivial
  | U, .inspect _i _hi cont, hsU, ⟨⟨j, hj⟩, hcont⟩ =>
      ⟨⟨j, (firstLive_filter_ne s (ords j) U hsU).trans hj⟩,
        fun v => isMenuOrders_filter_ne s ords (cont v) (fun h => hsU (Finset.erase_subset _ _ h)) (hcont v)⟩

def pullBoxFront {n k h : ℕ} (s : Fin n) :
    ∀ {U : Finset (Fin n)}, Policy n k h U → ℝ → Policy n k h (U.erase s)
  | U, .stop So Sc ho hc hh ht, _ =>
      if hs : s ∈ Sc then
        .stop (insert s So) (Sc.erase s)
          (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxSo
            · simp
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hmem => (Finset.mem_sdiff.mp (ho hxSo)).2 (Finset.erase_subset _ _ hmem)⟩)
          (Finset.erase_subset_erase s hc)
          (le_trans Finset.card_erase_le hh)
          (by
            have hle : (insert s So).card ≤ So.card + 1 := Finset.card_insert_le _ _
            have heq : (Sc.erase s).card + 1 = Sc.card := Finset.card_erase_add_one hs
            omega)
      else
        .stop So Sc
          (by
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hmem => (Finset.mem_sdiff.mp (ho hx)).2 (Finset.erase_subset _ _ hmem)⟩)
          (Finset.subset_erase.mpr ⟨hc, hs⟩) hh ht
  | U, .inspect i hi cont, v =>
      if his : i = s then
        his ▸ cont v
      else
        .inspect i (Finset.mem_erase.mpr ⟨his, hi⟩)
          (fun w => (Finset.erase_right_comm (s := U) (a := i) (b := s)) ▸ pullBoxFront s (cont w) v)

private theorem list_sum_map_mul_left (c : ℝ) (L : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (L.map fun pv => pv.1 * (c * f pv)).sum = c * (L.map fun pv => pv.1 * f pv).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_add (L : List (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    (L.map fun pv => pv.1 * (f pv + g pv)).sum =
      (L.map fun pv => pv.1 * f pv).sum + (L.map fun pv => pv.1 * g pv).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem evalPolicy_pullBoxFront {n : ℕ} (inst : Instance n) (s : Fin n)
    (hcost : (inst.boxes s).cost = 0) :
    ∀ {U : Finset (Fin n)} (π : Policy n inst.k inst.h U), s ∈ U → ∀ obs : Fin n → ℝ,
      evalPolicy inst π obs =
        ((inst.boxes s).support.map fun pv =>
          pv.1 * evalPolicy inst (pullBoxFront s π pv.2) (Function.update obs s pv.2)).sum
  | U, .stop So Sc ho hc hh ht, hsU, obs => by
      have hsSo : s ∉ So := fun h => (Finset.mem_sdiff.mp (ho h)).2 hsU
      by_cases hsSc : s ∈ Sc
      · simp only [pullBoxFront, hsSc, ↓reduceDIte, evalPolicy]
        have hsum_ins : ∀ v : ℝ,
            ∑ i ∈ insert s So, Function.update obs s v i = v + ∑ i ∈ So, obs i := by
          intro v
          rw [Finset.sum_insert hsSo, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi => by
            have hi_ne : i ≠ s := fun h => by rw [h] at hi; exact hsSo hi
            exact Function.update_of_ne hi_ne v obs
        have hsum_er : ∑ j ∈ Sc.erase s, (inst.boxes j).mean + (inst.boxes s).mean =
            ∑ j ∈ Sc, (inst.boxes j).mean := Finset.sum_erase_add _ _ hsSc
        have hexpand : ((inst.boxes s).support.map fun pv =>
            pv.1 * (∑ i ∈ insert s So, Function.update obs s pv.2 i +
              ∑ j ∈ Sc.erase s, (inst.boxes j).mean)).sum =
            ((inst.boxes s).support.map fun pv => pv.1 * pv.2).sum +
            ((inst.boxes s).support.map Prod.fst).sum *
              (∑ i ∈ So, obs i + ∑ j ∈ Sc.erase s, (inst.boxes j).mean) := by
          have hm : ((inst.boxes s).support.map fun pv =>
              pv.1 * (∑ i ∈ insert s So, Function.update obs s pv.2 i +
                ∑ j ∈ Sc.erase s, (inst.boxes j).mean)) =
              ((inst.boxes s).support.map fun pv =>
                pv.1 * (pv.2 + (∑ i ∈ So, obs i + ∑ j ∈ Sc.erase s, (inst.boxes j).mean))) :=
            List.map_congr_left fun pv _ => by rw [hsum_ins pv.2]; ring
          rw [hm]
          induction (inst.boxes s).support with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hexpand, (inst.boxes s).prob_sum, one_mul]
        change ∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean =
          (inst.boxes s).mean + (∑ i ∈ So, obs i + ∑ j ∈ Sc.erase s, (inst.boxes j).mean)
        linarith
      · simp only [pullBoxFront, hsSc, ↓reduceDIte, evalPolicy]
        have hsum_eq : ∀ v : ℝ, ∑ i ∈ So, Function.update obs s v i = ∑ i ∈ So, obs i := fun v =>
          Finset.sum_congr rfl fun i hi => by
            have hi_ne : i ≠ s := fun h => by rw [h] at hi; exact hsSo hi
            exact Function.update_of_ne hi_ne v obs
        have hm : ((inst.boxes s).support.map fun pv =>
            pv.1 * (∑ i ∈ So, Function.update obs s pv.2 i + ∑ j ∈ Sc, (inst.boxes j).mean)) =
            ((inst.boxes s).support.map fun pv =>
              pv.1 * (∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean)) :=
          List.map_congr_left fun pv _ => by rw [hsum_eq pv.2]
        rw [hm]
        have hconst : ((inst.boxes s).support.map fun pv =>
            pv.1 * (∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean)).sum =
            ((inst.boxes s).support.map Prod.fst).sum *
              (∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean) := by
          induction (inst.boxes s).support with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hconst, (inst.boxes s).prob_sum, one_mul]
  | U, .inspect i hi cont, hsU, obs => by
      by_cases his : i = s
      · subst his
        simp only [pullBoxFront, ↓reduceDIte, evalPolicy, hcost, sub_zero]
      · simp only [pullBoxFront, his, ↓reduceDIte, evalPolicy]
        have hsU' : s ∈ U.erase i := Finset.mem_erase.mpr ⟨Ne.symm his, hsU⟩
        have hinner : ((inst.boxes i).support.map fun qw =>
            qw.1 * evalPolicy inst (cont qw.2) (Function.update obs i qw.2)).sum =
            ((inst.boxes i).support.map fun qw =>
              qw.1 * ((inst.boxes s).support.map fun pv =>
                pv.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                  (Function.update (Function.update obs s pv.2) i qw.2)).sum).sum := by
          have hm1 : ((inst.boxes i).support.map fun qw =>
              qw.1 * evalPolicy inst (cont qw.2) (Function.update obs i qw.2)) =
              ((inst.boxes i).support.map fun qw =>
                qw.1 * ((inst.boxes s).support.map fun pv =>
                  pv.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                    (Function.update (Function.update obs s pv.2) i qw.2)).sum) := by
            apply List.map_congr_left
            intro qw _
            congr 1
            rw [evalPolicy_pullBoxFront inst s hcost (cont qw.2) hsU' (Function.update obs i qw.2)]
            have hm2 : ((inst.boxes s).support.map fun pv =>
                pv.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                  (Function.update (Function.update obs i qw.2) s pv.2)) =
                ((inst.boxes s).support.map fun pv =>
                  pv.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                    (Function.update (Function.update obs s pv.2) i qw.2)) :=
              List.map_congr_left fun pv _ => by rw [Function.update_comm his]
            rw [hm2]
          rw [hm1]
        have hswap : ∀ (Li Ls : List (ℝ × ℝ)) (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
            (Li.map fun qw => qw.1 * (Ls.map fun pv => pv.1 * F qw pv).sum).sum =
            (Ls.map fun pv => pv.1 * (Li.map fun qw => qw.1 * F qw pv).sum).sum := by
          intro Li Ls F
          induction Li with
          | nil =>
              simp only [List.map_nil, List.sum_nil]
              induction Ls with
              | nil => simp
              | cons _ _ ihs => rw [List.map_cons, List.sum_cons, mul_zero, zero_add]; exact ihs
          | cons a r ihi =>
              simp only [List.map_cons, List.sum_cons, ihi]
              have hsplit : (Ls.map fun pv => pv.1 * (a.1 * F a pv + (r.map fun qw => qw.1 * F qw pv).sum)).sum =
                  a.1 * (Ls.map fun pv => pv.1 * F a pv).sum +
                  (Ls.map fun pv => pv.1 * (r.map fun qw => qw.1 * F qw pv).sum).sum := by
                rw [list_sum_map_add, list_sum_map_mul_left]
              exact hsplit.symm
        rw [hinner, hswap]
        have hrhs : ((inst.boxes s).support.map fun pv =>
            pv.1 * (((inst.boxes i).support.map fun qw =>
              qw.1 * evalPolicy inst ((Finset.erase_right_comm (s := U) (a := i) (b := s)) ▸ pullBoxFront s (cont qw.2) pv.2)
                (Function.update (Function.update obs s pv.2) i qw.2)).sum - (inst.boxes i).cost)).sum =
            ((inst.boxes s).support.map fun pv =>
              pv.1 * ((inst.boxes i).support.map fun qw =>
                qw.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                  (Function.update (Function.update obs s pv.2) i qw.2)).sum).sum - (inst.boxes i).cost := by
          have hsub : ∀ Ls : List (ℝ × ℝ), (Ls.map Prod.fst).sum = 1 →
              ∀ (G : ℝ × ℝ → ℝ),
              (Ls.map fun pv => pv.1 * (G pv - (inst.boxes i).cost)).sum =
                (Ls.map fun pv => pv.1 * G pv).sum - (inst.boxes i).cost := by
            intro Ls hLs G
            have hs1 : ∀ L : List (ℝ × ℝ),
                (L.map fun pv => pv.1 * (G pv - (inst.boxes i).cost)).sum =
                  (L.map fun pv => pv.1 * G pv).sum - (L.map Prod.fst).sum * (inst.boxes i).cost := by
              intro L
              induction L with
              | nil => simp
              | cons a r ih =>
                  simp only [List.map_cons, List.sum_cons]
                  rw [ih]; ring
            rw [hs1 Ls, hLs, one_mul]
          rw [hsub _ (inst.boxes s).prob_sum]
          have hmul_c : ((inst.boxes s).support.map fun pv =>
              pv.1 * ((inst.boxes i).support.map fun qw =>
                qw.1 * evalPolicy inst ((Finset.erase_right_comm (s := U) (a := i) (b := s)) ▸ pullBoxFront s (cont qw.2) pv.2)
                  (Function.update (Function.update obs s pv.2) i qw.2)).sum) =
              ((inst.boxes s).support.map fun pv =>
                pv.1 * ((inst.boxes i).support.map fun qw =>
                  qw.1 * evalPolicy inst (pullBoxFront s (cont qw.2) pv.2)
                    (Function.update (Function.update obs s pv.2) i qw.2)).sum) :=
            List.map_congr_left fun pv _ => by
              congr 1; congr 1
              exact List.map_congr_left fun qw _ => by rw [evalPolicy_cast]
          rw [hmul_c]
        linarith

theorem isSingleOrder_pullBoxFront {n k h : ℕ} (s : Fin n) (ord : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U) (v : ℝ),
      IsSingleOrder ord π → IsSingleOrder (ord.filter (· ≠ s)) (pullBoxFront s π v)
  | _, .stop _ _ _ _ _ _, _, _ => by dsimp only [pullBoxFront]; split_ifs <;> trivial
  | U, .inspect i hi cont, v, ⟨hfl, hcont⟩ => by
      by_cases his : i = s
      · subst his
        simp only [pullBoxFront, ↓reduceDIte]
        exact isSingleOrder_filter_ne i ord (cont v) (by simp) (hcont v)
      · simp only [pullBoxFront, his, ↓reduceDIte, IsSingleOrder]
        refine ⟨firstLive_erase_ne s i his ord U hfl, fun w => ?_⟩
        rw [isSingleOrder_cast]
        exact isSingleOrder_pullBoxFront s ord (cont w) v (hcont w)

theorem isTwoOrder_pullBoxFront {n k h : ℕ} (s : Fin n) (ord₁ ord₂ : List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U) (v : ℝ),
      IsTwoOrder ord₁ ord₂ π →
      IsTwoOrder (ord₁.filter (· ≠ s)) (ord₂.filter (· ≠ s)) (pullBoxFront s π v)
  | U, .stop _ _ _ _ _ _, v, hπ => by
      dsimp only [pullBoxFront]
      split_ifs
      · unfold IsTwoOrder; exact Or.inr trivial
      · unfold IsTwoOrder; exact Or.inr trivial
  | U, .inspect i hi cont, v, hπ => by
      unfold IsTwoOrder at hπ ⊢
      rcases hπ with h2 | h1
      · exact Or.inl (isSingleOrder_pullBoxFront s ord₂ (.inspect i hi cont) v h2)
      · by_cases his : i = s
        · subst his
          simp only [pullBoxFront, ↓reduceDIte]
          have hres := isTwoOrder_filter_ne i ord₁ ord₂ (cont v) (by simp) (h1.2 v)
          unfold IsTwoOrder at hres
          exact hres
        · simp only [pullBoxFront, his, ↓reduceDIte]
          refine Or.inr ⟨firstLive_erase_ne s i his ord₁ U h1.1, fun w => ?_⟩
          rw [isTwoOrder_cast (Finset.erase_right_comm (s := U) (a := i) (b := s))]
          exact isTwoOrder_pullBoxFront s ord₁ ord₂ (cont w) v (h1.2 w)

theorem isMenuOrders_pullBoxFront {n k h r : ℕ} (s : Fin n) (ords : Fin r → List (Fin n)) :
    ∀ {U : Finset (Fin n)} (π : Policy n k h U) (v : ℝ),
      IsMenuOrders ords π →
      IsMenuOrders (fun j => (ords j).filter (· ≠ s)) (pullBoxFront s π v)
  | _, .stop _ _ _ _ _ _, _, _ => by dsimp only [pullBoxFront]; split_ifs <;> trivial
  | U, .inspect i hi cont, v, ⟨⟨j, hj⟩, hcont⟩ => by
      by_cases his : i = s
      · subst his
        simp only [pullBoxFront, ↓reduceDIte]
        exact isMenuOrders_filter_ne i ords (cont v) (by simp) (hcont v)
      · simp only [pullBoxFront, his, ↓reduceDIte, IsMenuOrders]
        refine ⟨⟨j, firstLive_erase_ne s i his (ords j) U hj⟩, fun w => ?_⟩
        rw [isMenuOrders_cast]
        exact isMenuOrders_pullBoxFront s ords (cont w) v (hcont w)

def castPolicy {n k h : ℕ} {U V : Finset (Fin n)} (hUV : U = V) (π : Policy n k h U) :
    Policy n k h V :=
  hUV ▸ π

@[simp] theorem evalPolicy_castPolicy {n : ℕ} (inst : Instance n) {U V : Finset (Fin n)}
    (hUV : U = V) (π : Policy n inst.k inst.h U) (obs : Fin n → ℝ) :
    evalPolicy inst (castPolicy hUV π) obs = evalPolicy inst π obs := by
  subst hUV; rfl

@[simp] theorem isSingleOrder_castPolicy {n k h : ℕ} (ord : List (Fin n)) {U V : Finset (Fin n)}
    (hUV : U = V) (π : Policy n k h U) :
    IsSingleOrder ord (castPolicy hUV π) ↔ IsSingleOrder ord π := by
  subst hUV; rfl

private theorem card_le_two_subset {m : ℕ} {T : Finset (Fin (m + 1))} (hT : T.card ≤ 2) :
    ∃ x y : Fin (m + 1), T ⊆ {x, y} := by
  by_cases h0 : T.card = 0
  · rw [Finset.card_eq_zero.mp h0]; exact ⟨0, 0, Finset.empty_subset _⟩
  · by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨x, x, by simp⟩
    · have h2 : T.card = 2 := by omega
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨x, y, Subset.rfl⟩

theorem stopVal_eq_topKSum_of_hhk {n : ℕ} (inst : Instance n) (hhk : inst.h = inst.k)
    (U : Finset (Fin n)) (obs : Fin n → ℝ) :
    stopVal inst U obs =
      topKSum inst.k ((Finset.univ \ U).toList.map obs ++ U.toList.map fun j => (inst.boxes j).mean) := by
  let val : Fin n → ℝ := fun i => if i ∈ U then (inst.boxes i).mean else obs i
  have hperm : ((Finset.univ \ U).toList.map obs ++ U.toList.map fun j => (inst.boxes j).mean).Perm
      ((List.finRange n).map val) := by
    have hO : (Finset.univ \ U).toList.map obs = (Finset.univ \ U).toList.map val :=
      List.map_congr_left fun i hi => by
        have hiU : i ∉ U := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
        simp [val, hiU]
    have hC : (U.toList.map fun j => (inst.boxes j).mean) = U.toList.map val :=
      List.map_congr_left fun j hj => by
        have hjU : j ∈ U := Finset.mem_toList.mp hj
        simp [val, hjU]
    rw [hO, hC, ← List.map_append]
    apply List.Perm.map
    rw [List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun x hx y hy hxy => by
          subst hxy
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_toList.mp hy)⟩)
      (List.nodup_finRange n)]
    intro x
    simp [List.mem_finRange]
    tauto
  rw [topKSum_perm hperm]
  apply le_antisymm
  · obtain ⟨So, Sc, ho, hc, _hh, ht, heq⟩ := stopVal_attained inst U obs
    rw [heq]
    have hdisj : Disjoint So Sc :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (ho hx1)).2 (hc hx2)
    let T : Finset (Fin ((List.finRange n).map val).length) :=
      Finset.univ.filter fun idx => ⟨idx.1, by simpa using idx.2⟩ ∈ So ∪ Sc
    have hT_eq : T.card = (So ∪ Sc).card := by
      refine Finset.card_bij (fun idx _ => (⟨idx.1, by simpa using idx.2⟩ : Fin n))
        (fun idx hidx => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hidx; exact hidx)
        (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin n => z.1) hab))
        (fun x hx => ⟨⟨x.1, by simp [x.2]⟩, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx, rfl⟩)
    have hT_le : T.card ≤ inst.k := by
      rw [hT_eq, Finset.card_union_of_disjoint hdisj]; exact ht
    have hT_sum : ∑ idx ∈ T, ((List.finRange n).map val)[idx] =
        ∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean := by
      have h1 : ∑ idx ∈ T, ((List.finRange n).map val)[idx] = ∑ x ∈ So ∪ Sc, val x := by
        refine Finset.sum_bij (fun idx _ => (⟨idx.1, by simpa using idx.2⟩ : Fin n))
          (fun idx hidx => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hidx; exact hidx)
          (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin n => z.1) hab))
          (fun x hx => ⟨⟨x.1, by simp [x.2]⟩, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx, rfl⟩)
          (fun idx _ => by simp)
      rw [h1, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [val, (Finset.mem_sdiff.mp (ho hi)).2]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [val, hc hj]
    rw [← hT_sum]
    exact topKSum_ge_subset inst.k ((List.finRange n).map val) hT_le
  · obtain ⟨T, hT_le, hT_eq⟩ := topKSum_attained inst.k ((List.finRange n).map val)
    rw [hT_eq]
    let S : Finset (Fin n) := Finset.univ.filter fun x => ∃ idx ∈ T, idx.1 = x.1
    have hS_card : S.card = T.card := by
      refine Finset.card_bij (fun x _ => (⟨x.1, by simp [x.2]⟩ : Fin ((List.finRange n).map val).length))
        (fun x hx => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨idx, hidx, hval⟩
          convert hidx using 1; exact Fin.ext hval.symm)
        (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin ((List.finRange n).map val).length => z.1) hab))
        (fun idx hidx => ⟨⟨idx.1, by simpa using idx.2⟩,
          by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨idx, hidx, rfl⟩, rfl⟩)
    let So := S.filter (· ∉ U)
    let Sc := S.filter (· ∈ U)
    have hdisj : Disjoint So Sc :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : So ∪ Sc = S := by ext x; simp [So, Sc]; tauto
    have ho : So ⊆ Finset.univ \ U := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hc : Sc ⊆ U := fun x hx => (Finset.mem_filter.mp hx).2
    have htot : So.card + Sc.card ≤ inst.k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]; exact hT_le
    have hh : Sc.card ≤ inst.h := hhk ▸ (Nat.le_trans (Nat.le_add_left _ _) htot)
    have hsum : ∑ idx ∈ T, ((List.finRange n).map val)[idx] =
        ∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean := by
      have h1 : ∑ idx ∈ T, ((List.finRange n).map val)[idx] = ∑ x ∈ S, val x := by
        refine Finset.sum_bij (fun idx _ => (⟨idx.1, by simpa using idx.2⟩ : Fin n))
          (fun idx hidx => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨idx, hidx, rfl⟩)
          (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin n => z.1) hab))
          (fun x hx => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨idx, hidx, hval⟩
            exact ⟨idx, hidx, Fin.ext hval⟩)
          (fun idx _ => by simp)
      rw [h1, ← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [val, (Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [val, (Finset.mem_filter.mp hj).2]
    rw [hsum]
    exact stopVal_ge inst obs ho hc hh htot

theorem bellmanV_empty {n : ℕ} (inst : Instance n) (obs : Fin n → ℝ) :
    bellmanV inst ∅ obs = stopVal inst ∅ obs := by
  conv_lhs => unfold bellmanV
  simp

theorem bellmanV_singleton {n : ℕ} (inst : Instance n) (a : Fin n) (obs : Fin n → ℝ) :
    bellmanV inst {a} obs =
      max (stopVal inst {a} obs)
        (((inst.boxes a).support.map fun pv =>
          pv.1 * bellmanV inst ∅ (Function.update obs a pv.2)).sum - (inst.boxes a).cost) := by
  have her : ({a} : Finset (Fin n)).erase a = ∅ := by ext x; simp
  have hne : ({a} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty a
  conv_lhs => unfold bellmanV
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro ⟨i, hi⟩ _
    have rfl_i : i = a := Finset.mem_singleton.mp hi
    subst rfl_i
    dsimp only
    rw [her]
  · have hle := Finset.le_sup' (fun x : {x // x ∈ ({a} : Finset (Fin n))} =>
      ((inst.boxes x.1).support.map fun pv =>
        pv.1 * bellmanV inst (({a} : Finset (Fin n)).erase x.1) (Function.update obs x.1 pv.2)).sum -
        (inst.boxes x.1).cost) (Finset.mem_attach _ ⟨a, Finset.mem_singleton_self a⟩)
    dsimp only at hle
    rw [her] at hle
    exact hle

theorem bellmanV_pair {n : ℕ} (inst : Instance n) {a b : Fin n} (hab : a ≠ b) (obs : Fin n → ℝ) :
    bellmanV inst {a, b} obs =
      max (stopVal inst {a, b} obs)
        (max
          (((inst.boxes a).support.map fun pv =>
            pv.1 * bellmanV inst {b} (Function.update obs a pv.2)).sum - (inst.boxes a).cost)
          (((inst.boxes b).support.map fun pv =>
            pv.1 * bellmanV inst {a} (Function.update obs b pv.2)).sum - (inst.boxes b).cost)) := by
  have hne : ({a, b} : Finset (Fin n)) ≠ ∅ := Finset.insert_ne_empty a {b}
  have herA : ({a, b} : Finset (Fin n)).erase a = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl⟩; exact absurd rfl hxa; rfl
    · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
  have herB : ({a, b} : Finset (Fin n)).erase b = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl⟩; rfl; exact absurd rfl hxb
    · rintro rfl; exact ⟨hab, Or.inl rfl⟩
  conv_lhs => unfold bellmanV
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro ⟨i, hi⟩ _
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · dsimp only; rw [herA]; exact le_max_left _ _
    · rcases Finset.mem_singleton.mp hi' with rfl
      dsimp only; rw [herB]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · have hle := Finset.le_sup' (fun x : {x // x ∈ ({a, b} : Finset (Fin n))} =>
        ((inst.boxes x.1).support.map fun pv =>
          pv.1 * bellmanV inst (({a, b} : Finset (Fin n)).erase x.1) (Function.update obs x.1 pv.2)).sum -
          (inst.boxes x.1).cost) (Finset.mem_attach _ ⟨a, Finset.mem_insert_self a {b}⟩)
      dsimp only at hle; rw [herA] at hle; exact hle
    · have hle := Finset.le_sup' (fun x : {x // x ∈ ({a, b} : Finset (Fin n))} =>
        ((inst.boxes x.1).support.map fun pv =>
          pv.1 * bellmanV inst (({a, b} : Finset (Fin n)).erase x.1) (Function.update obs x.1 pv.2)).sum -
          (inst.boxes x.1).cost) (Finset.mem_attach _ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
      dsimp only at hle; rw [herB] at hle; exact hle

private theorem topKSum2_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    topKSum 2 [a, b, c] = max (a + b) (max (a + c) (b + c)) := by
  have hle : topKSum 2 [a, b, c] ≤ max (a + b) (max (a + c) (b + c)) := by
    obtain ⟨T, hT2, hTeq⟩ := topKSum_attained 2 [a, b, c]
    rw [hTeq]
    have hlen : ([a, b, c] : List ℝ).length = 3 := rfl
    obtain ⟨x, y, hxy⟩ := @card_le_two_subset 2 T hT2
    calc ∑ i ∈ T, ([a, b, c] : List ℝ)[i]
        ≤ ∑ i ∈ ({x, y} : Finset (Fin ([a, b, c].length))), ([a, b, c] : List ℝ)[i] := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hxy
          intro i _ _
          rcases i with ⟨i, hi⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
      _ ≤ _ := by
          rcases x with ⟨x, hx⟩
          rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
          · rcases y with ⟨y, hy⟩
            rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl
            all_goals (first
              | (rw [Finset.pair_eq_singleton, Finset.sum_singleton]; dsimp)
              | (rw [Finset.sum_pair (by intro h; simp only [Fin.ext_iff] at h; omega)]; dsimp))
            all_goals first
              | exact le_max_left _ _
              | exact le_max_of_le_left (by linarith)
              | exact le_max_of_le_right (le_max_left _ _)
              | exact le_max_of_le_right (le_max_right _ _)
              | exact le_max_of_le_right (le_max_of_le_left (by linarith))
              | exact le_max_of_le_right (le_max_of_le_right (by linarith))
  have hge : max (a + b) (max (a + c) (b + c)) ≤ topKSum 2 [a, b, c] := by
    have hc01 : ({0, 1} : Finset (Fin 3)).card ≤ 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 3)).card ≤ 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 3)).card ≤ 2 := by decide
    refine max_le ?_ (max_le ?_ ?_)
    · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using topKSum_ge_subset 2 [a, b, c] hc01
    · simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using topKSum_ge_subset 2 [a, b, c] hc02
    · simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using topKSum_ge_subset 2 [a, b, c] hc12
  exact le_antisymm hle hge

private theorem topKSum2_four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    topKSum 2 [a, b, c, d] = max (max (a + b) (a + c)) (max (max (a + d) (b + c)) (max (b + d) (c + d))) := by
  have hle : topKSum 2 [a, b, c, d] ≤
      max (max (a + b) (a + c)) (max (max (a + d) (b + c)) (max (b + d) (c + d))) := by
    obtain ⟨T, hT2, hTeq⟩ := topKSum_attained 2 [a, b, c, d]
    rw [hTeq]
    have hlen : ([a, b, c, d] : List ℝ).length = 4 := rfl
    obtain ⟨x, y, hxy⟩ := @card_le_two_subset 3 T hT2
    calc ∑ i ∈ T, ([a, b, c, d] : List ℝ)[i]
        ≤ ∑ i ∈ ({x, y} : Finset (Fin ([a, b, c, d].length))), ([a, b, c, d] : List ℝ)[i] := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hxy
          intro i _ _
          rcases i with ⟨i, hi⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
          · exact hd
      _ ≤ _ := by
          rcases x with ⟨x, hx⟩
          rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
          · rcases y with ⟨y, hy⟩
            rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl | rfl
            all_goals (first
              | (rw [Finset.pair_eq_singleton, Finset.sum_singleton]; dsimp)
              | (rw [Finset.sum_pair (by intro h; simp only [Fin.ext_iff] at h; omega)]; dsimp))
            all_goals (simp only [le_max_iff]; first
              | left; left; linarith | left; right; linarith
              | right; left; left; linarith | right; left; right; linarith
              | right; right; left; linarith | right; right; right; linarith)
  have hge : max (max (a + b) (a + c)) (max (max (a + d) (b + c)) (max (b + d) (c + d))) ≤
      topKSum 2 [a, b, c, d] := by
    have hc01 : ({0, 1} : Finset (Fin 4)).card ≤ 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 4)).card ≤ 2 := by decide
    have hc03 : ({0, 3} : Finset (Fin 4)).card ≤ 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 4)).card ≤ 2 := by decide
    have hc13 : ({1, 3} : Finset (Fin 4)).card ≤ 2 := by decide
    have hc23 : ({2, 3} : Finset (Fin 4)).card ≤ 2 := by decide
    refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
    · simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using topKSum_ge_subset 2 [a, b, c, d] hc01
    · simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] using topKSum_ge_subset 2 [a, b, c, d] hc02
    · simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] using topKSum_ge_subset 2 [a, b, c, d] hc03
    · simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using topKSum_ge_subset 2 [a, b, c, d] hc12
    · simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] using topKSum_ge_subset 2 [a, b, c, d] hc13
    · simpa [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using topKSum_ge_subset 2 [a, b, c, d] hc23
  exact le_antisymm hle hge

theorem bellmanO1_le_bellmanV {n : ℕ} (inst : Instance n) (ord : List (Fin n)) :
    ∀ (V : Finset (Fin n)) (obs : Fin n → ℝ), bellmanO1 inst ord V obs ≤ bellmanV inst V obs := by
  have hstop_le : ∀ (V : Finset (Fin n)) (obs : Fin n → ℝ), stopVal inst V obs ≤ bellmanV inst V obs := by
    intro V obs
    conv_rhs => unfold bellmanV
    split_ifs with hV
    · subst hV; exact le_rfl
    · exact le_max_left _ _
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | ind m ih =>
      intro obs
      conv_lhs => unfold bellmanO1
      cases hfl : firstLive ord V with
      | none => exact hstop_le V obs
      | some i =>
          by_cases hi : i ∈ V
          · simp only [hi, ↓reduceDIte]
            apply max_le (hstop_le V obs)
            have hlt : (V.erase i).card < m := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi
            have hmap : ((inst.boxes i).support.map fun pv =>
                pv.1 * bellmanO1 inst ord (V.erase i) (Function.update obs i pv.2)).sum - (inst.boxes i).cost ≤
                ((inst.boxes i).support.map fun pv =>
                  pv.1 * bellmanV inst (V.erase i) (Function.update obs i pv.2)).sum - (inst.boxes i).cost := by
              apply sub_le_sub_right
              apply list_sum_map_le
              intro pv hpv
              exact mul_le_mul_of_nonneg_left (ih (V.erase i).card hlt (V.erase i) rfl _)
                ((inst.boxes i).prob_nonneg pv hpv)
            refine hmap.trans ?_
            have hVne : V ≠ ∅ := Finset.ne_empty_of_mem hi
            conv_rhs => unfold bellmanV
            rw [dite_eq_right_of_eq_false (eq_false hVne)]
            apply le_max_of_le_right
            exact Finset.le_sup' (f := fun j : {x // x ∈ V} =>
              match j with
              | ⟨x, _⟩ => ((inst.boxes x).support.map fun pv : ℝ × ℝ =>
                  pv.1 * bellmanV inst (V.erase x) (Function.update obs x pv.2)).sum -
                  (inst.boxes x).cost) (Finset.mem_attach V ⟨i, hi⟩)
          · simp only [hi, ↓reduceDIte]; exact hstop_le V obs

private theorem one_order_upper_O1_ub (p : ℝ) (hp0 : 0 < p) (hp8 : p < 1 / 8) (inst : Instance 4)
    (hstop01 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      stopVal inst {0, 1} obs = if obs 3 = 0 then 13 / 8 else 2)
    (hbell01_openA : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      ((inst.boxes 0).support.map fun pv =>
        pv.1 * bellmanV inst {1} (Function.update obs 0 pv.2)).sum -
        (inst.boxes 0).cost = if obs 3 = 0 then 13 / 8 - p / 2 else 17 / 8 - p)
    (hbell01_openB : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      ((inst.boxes 1).support.map fun pv =>
        pv.1 * bellmanV inst {0} (Function.update obs 1 pv.2)).sum -
        (inst.boxes 1).cost = if obs 3 = 0 then 7 / 4 - p / 2 else 2 - p)
    (hbell01 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      bellmanV inst {0, 1} obs = if obs 3 = 0 then 7 / 4 - p / 2 else 17 / 8 - p)
    (hred : ∀ (π : Policy 4 inst.k inst.h Finset.univ),
      ∃ (π0 π1 : Policy 4 inst.k inst.h {0, 1}),
        evalPolicy inst π (fun _ => 0) =
          (1 / 2 : ℝ) * evalPolicy inst π0 ![0, 0, 1, 0] +
          (1 / 2 : ℝ) * evalPolicy inst π1 ![0, 0, 1, 1] ∧
        (∀ ord, IsSingleOrder ord π →
          ∃ ord' : List (Fin 4), IsSingleOrder ord' π0 ∧ IsSingleOrder ord' π1)) :
    ∀ ord : List (Fin 4), ∀ π : Policy 4 inst.k inst.h Finset.univ,
      IsSingleOrder ord π → evalPolicy inst π (fun _ => 0) ≤ 15 / 8 - p / 4 := by
  intro ord π hord
  obtain ⟨π0, π1, hred_eq, hred_ord⟩ := hred π
  obtain ⟨ord', hord0, hord1⟩ := hred_ord ord hord
  rw [hred_eq]
  have h0_le : evalPolicy inst π0 ![0, 0, 1, 0] ≤ bellmanO1 inst ord' {0, 1} ![0, 0, 1, 0] :=
    evalO1_le_bellmanO1 inst ord' π0 hord0 ![0, 0, 1, 0]
  have h1_le : evalPolicy inst π1 ![0, 0, 1, 1] ≤ bellmanO1 inst ord' {0, 1} ![0, 0, 1, 1] :=
    evalO1_le_bellmanO1 inst ord' π1 hord1 ![0, 0, 1, 1]
  have hO1_le_V := bellmanO1_le_bellmanV inst ord'
  have hfl_cases : firstLive ord' {0, 1} = none ∨ firstLive ord' {0, 1} = some 0 ∨
      firstLive ord' {0, 1} = some 1 := by
    cases h : firstLive ord' {0, 1} with
    | none => exact Or.inl rfl
    | some i =>
        have hi := firstLive_mem h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
  rcases hfl_cases with hnone | hsome0 | hsome1
  · have ha0 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 0] = 13 / 8 := by
      unfold bellmanO1; rw [hnone]; simpa using hstop01 ![0, 0, 1, 0] rfl (Or.inl rfl)
    have ha1 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 1] = 2 := by
      unfold bellmanO1; rw [hnone]; simpa using hstop01 ![0, 0, 1, 1] rfl (Or.inr rfl)
    linarith
  · have ha0 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 0] ≤ 13 / 8 := by
      conv_lhs => unfold bellmanO1
      rw [hsome0]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceDIte]
      have hst : stopVal inst {0, 1} ![0, 0, 1, 0] = 13 / 8 := by simpa using hstop01 ![0, 0, 1, 0] rfl (Or.inl rfl)
      have hbr : ((inst.boxes 0).support.map fun pv =>
          pv.1 * bellmanO1 inst ord' (({0, 1} : Finset (Fin 4)).erase 0) (Function.update ![0, 0, 1, 0] 0 pv.2)).sum -
          (inst.boxes 0).cost ≤ 13 / 8 - p / 2 := by
        have hsub : ((inst.boxes 0).support.map fun pv =>
            pv.1 * bellmanO1 inst ord' (({0, 1} : Finset (Fin 4)).erase 0) (Function.update ![0, 0, 1, 0] 0 pv.2)).sum -
            (inst.boxes 0).cost ≤
            ((inst.boxes 0).support.map fun pv =>
              pv.1 * bellmanV inst (({0, 1} : Finset (Fin 4)).erase 0) (Function.update ![0, 0, 1, 0] 0 pv.2)).sum -
              (inst.boxes 0).cost := by
          apply sub_le_sub_right
          apply list_sum_map_le
          intro pv hpv
          exact mul_le_mul_of_nonneg_left (hO1_le_V _ _) ((inst.boxes 0).prob_nonneg pv hpv)
        refine hsub.trans_eq ?_
        have her01 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by ext x; fin_cases x <;> simp
        rw [her01]
        simpa using hbell01_openA ![0, 0, 1, 0] rfl (Or.inl rfl)
      rw [hst]; exact max_le le_rfl (le_trans hbr (by linarith))
    have ha1 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 1] ≤ 17 / 8 - p := by
      exact (hO1_le_V {0, 1} ![0, 0, 1, 1]).trans_eq (by simpa using hbell01 ![0, 0, 1, 1] rfl (Or.inr rfl))
    linarith
  · have ha0 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 0] ≤ 7 / 4 - p / 2 :=
      (hO1_le_V {0, 1} ![0, 0, 1, 0]).trans_eq (by simpa using hbell01 ![0, 0, 1, 0] rfl (Or.inl rfl))
    have ha1 : bellmanO1 inst ord' {0, 1} ![0, 0, 1, 1] ≤ 2 := by
      conv_lhs => unfold bellmanO1
      rw [hsome1]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceDIte]
      have hst : stopVal inst {0, 1} ![0, 0, 1, 1] = 2 := by simpa using hstop01 ![0, 0, 1, 1] rfl (Or.inr rfl)
      have hbr : ((inst.boxes 1).support.map fun pv =>
          pv.1 * bellmanO1 inst ord' (({0, 1} : Finset (Fin 4)).erase 1) (Function.update ![0, 0, 1, 1] 1 pv.2)).sum -
          (inst.boxes 1).cost ≤ 2 - p := by
        have hsub : ((inst.boxes 1).support.map fun pv =>
            pv.1 * bellmanO1 inst ord' (({0, 1} : Finset (Fin 4)).erase 1) (Function.update ![0, 0, 1, 1] 1 pv.2)).sum -
            (inst.boxes 1).cost ≤
            ((inst.boxes 1).support.map fun pv =>
              pv.1 * bellmanV inst (({0, 1} : Finset (Fin 4)).erase 1) (Function.update ![0, 0, 1, 1] 1 pv.2)).sum -
              (inst.boxes 1).cost := by
          apply sub_le_sub_right
          apply list_sum_map_le
          intro pv hpv
          exact mul_le_mul_of_nonneg_left (hO1_le_V _ _) ((inst.boxes 1).prob_nonneg pv hpv)
        refine hsub.trans_eq ?_
        have her10 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by ext x; fin_cases x <;> simp
        rw [her10]
        simpa using hbell01_openB ![0, 0, 1, 1] rfl (Or.inr rfl)
      rw [hst]; exact max_le le_rfl (le_trans hbr (by linarith))
    linarith

private def fourBoxEx_x0 (p : ℝ) : Policy 4 2 2 {0, 1} :=
  .inspect 1 (by simp) fun v =>
    if hv : v = 1 then
      .inspect 0 (by simp) fun w =>
        if hw : w = 5 / (8 * p) then
          .stop {0, 1} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
        else
          .stop {1, 2} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
    else
      .stop {2} {0} (by intro x; fin_cases x <;> simp) (by intro x; fin_cases x <;> simp)
        (by simp) (by simp)

/-- Parametric 4-box family showing `O_1 / V_2 → 30/31` and `749/772` at `p = 1/100`. -/
theorem one_order_upper_family (p : ℝ) (hp0 : 0 < p) (hp8 : p < 1 / 8) :
    let boxA : Box := ⟨1 / 2, [(1 - p, 0), (p, 5 / (8 * p))], by norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; linarith; simp at h; rw [h]; linarith,
      fun pv hpv => by
        rcases List.mem_cons.mp hpv with rfl | h
        · exact le_rfl
        · simp at h; rw [h]; positivity,
      by simp⟩
    let boxB : Box := ⟨1 / 8, [(1 / 2, 0), (1 / 2, 1)], by norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      by simp; norm_num⟩
    let boxAnc : Box := ⟨0, [(1, 1)], le_rfl,
      fun pv hpv => by simp at hpv; rw [hpv]; norm_num,
      fun pv hpv => by simp at hpv; rw [hpv]; norm_num,
      by simp⟩
    let boxSig : Box := ⟨0, [(1 / 2, 0), (1 / 2, 1)], le_rfl,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      by simp; norm_num⟩
    let inst : Instance 4 := ⟨![boxA, boxB, boxAnc, boxSig], 2, 2, by decide, by decide⟩
    optV inst = 31 / 16 - 3 * p / 4 ∧
    (∃ ord : List (Fin 4), ∃ π : Policy 4 2 2 Finset.univ,
      IsSingleOrder ord π ∧ evalPolicy inst π (fun _ => 0) = 15 / 8 - p / 4) ∧
    (∀ ord : List (Fin 4), ∀ π : Policy 4 2 2 Finset.univ,
      IsSingleOrder ord π → evalPolicy inst π (fun _ => 0) ≤ 15 / 8 - p / 4) := by
  intro boxA boxB boxAnc boxSig inst
  have hmeanA : boxA.mean = 5 / 8 := by
    simp only [Box.mean, boxA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    field_simp; ring
  have hmeanB : boxB.mean = 1 / 2 := by
    simp only [Box.mean, boxB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  have hk2 : inst.k = 2 := rfl
  have hmean0 : (inst.boxes 0).mean = 5 / 8 := hmeanA
  have hmean1 : (inst.boxes 1).mean = 1 / 2 := hmeanB
  have htop2_4 := topKSum2_four
  -- Exact stopVal lemmas for `U ⊆ {0, 1}` when `obs 2 = 1`
  have hstop01 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      stopVal inst {0, 1} obs = if obs 3 = 0 then 13 / 8 else 2 := by
    intro obs h2 h3
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ ({0, 1} : Finset (Fin 4))).toList.Perm [2, 3] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    have hC : ({0, 1} : Finset (Fin 4)).toList.Perm [0, 1] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    have hvals := topKSum_perm (k := 2) (List.Perm.append (hO.map obs) (hC.map fun j => (inst.boxes j).mean))
    rw [hvals]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, h2, hmean0, hmean1]
    rcases h3 with h30 | h31
    · simp only [h30, ↓reduceIte]
      rw [htop2_4 1 0 (5/8) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · have h10 : ¬ ((1 : ℝ) = 0) := by norm_num
      simp only [h31, h10, ↓reduceIte]
      rw [htop2_4 1 1 (5/8) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
  have hstop0 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) → (obs 1 = 0 ∨ obs 1 = 1) →
      stopVal inst {0} obs =
        if obs 3 = 1 then 2 else if obs 1 = 1 then 2 else 13 / 8 := by
    intro obs h2 h3 h1
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ ({0} : Finset (Fin 4))).toList.Perm [1, 2, 3] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    have hC : ({0} : Finset (Fin 4)).toList.Perm [0] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    rw [topKSum_perm (k := 2) (List.Perm.append (hO.map obs) (hC.map fun j => (inst.boxes j).mean))]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, h2, hmean0]
    rcases h3 with h30 | h31 <;> rcases h1 with h10 | h11
    · simp only [h30, h10]
      have hne : ¬ ((0 : ℝ) = 1) := by norm_num
      simp only [hne, ↓reduceIte]
      rw [htop2_4 0 1 0 (5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h30, h11]
      have hne : ¬ ((0 : ℝ) = 1) := by norm_num
      simp only [hne, ↓reduceIte]
      rw [htop2_4 1 1 0 (5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h31, h10, ↓reduceIte]
      rw [htop2_4 0 1 1 (5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h31, h11, ↓reduceIte]
      rw [htop2_4 1 1 1 (5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hstop1 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) → (obs 0 = 0 ∨ obs 0 = 5 / (8 * p)) →
      stopVal inst {1} obs =
        if obs 0 = 5 / (8 * p) then 5 / (8 * p) + 1 else if obs 3 = 1 then 2 else 3 / 2 := by
    intro obs h2 h3 h0
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ ({1} : Finset (Fin 4))).toList.Perm [0, 2, 3] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    have hC : ({1} : Finset (Fin 4)).toList.Perm [1] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    rw [topKSum_perm (k := 2) (List.Perm.append (hO.map obs) (hC.map fun j => (inst.boxes j).mean))]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, h2, hmean1]
    have h58p : 5 / (8 * p) > 5 := by
      rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
    rcases h0 with h00 | h0p <;> rcases h3 with h30 | h31
    · have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by linarith)
      simp only [h00, h30, hne, ↓reduceIte]
      have hne01 : ¬ ((0 : ℝ) = 1) := by norm_num
      simp only [hne01, ↓reduceIte]
      rw [htop2_4 0 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by linarith)
      simp only [h00, h31, hne, ↓reduceIte]
      rw [htop2_4 0 1 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0p, h30, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 1 0 (1 / 2) (by linarith) (by norm_num) le_rfl (by norm_num)]
      apply le_antisymm
      · refine max_le (max_le le_rfl (by linarith)) (max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_left _ _)
    · simp only [h0p, h31, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 1 1 (1 / 2) (by linarith) (by norm_num) (by norm_num) (by norm_num)]
      apply le_antisymm
      · refine max_le (max_le le_rfl le_rfl) (max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_left _ _)
  have hstop_empty : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      (obs 0 = 0 ∨ obs 0 = 5 / (8 * p)) → (obs 1 = 0 ∨ obs 1 = 1) →
      stopVal inst ∅ obs =
        if obs 0 = 5 / (8 * p) then 5 / (8 * p) + 1
        else if obs 3 = 1 ∨ obs 1 = 1 then 2 else 1 := by
    intro obs h2 h3 h0 h1
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ (∅ : Finset (Fin 4))).toList.Perm [0, 1, 2, 3] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    simp only [Finset.toList_empty, List.map_nil, List.append_nil]
    rw [topKSum_perm (k := 2) (hO.map obs)]
    simp only [List.map_cons, List.map_nil, h2]
    have h58p : 5 / (8 * p) > 5 := by
      rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
    have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by linarith)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
    · simp only [h0, h1, h3, hne, ↓reduceIte]
      have hf : ¬ ((0 : ℝ) = 1 ∨ (0 : ℝ) = 1) := by norm_num
      simp only [hf, ↓reduceIte]
      rw [htop2_4 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0, h1, h3, hne, ↓reduceIte, true_or]
      rw [htop2_4 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0, h1, h3, hne, ↓reduceIte, or_true]
      rw [htop2_4 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0, h1, h3, hne, ↓reduceIte, true_or]
      rw [htop2_4 0 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0, h1, h3, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 0 1 0 (by linarith) le_rfl (by norm_num) le_rfl]
      apply le_antisymm
      · refine max_le (max_le (by linarith) le_rfl) (max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_right _ _)
    · simp only [h0, h1, h3, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 0 1 1 (by linarith) le_rfl (by norm_num) (by norm_num)]
      apply le_antisymm
      · refine max_le (max_le (by linarith) le_rfl) (max_le (max_le le_rfl (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_right _ _)
    · simp only [h0, h1, h3, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 1 1 0 (by linarith) (by norm_num) (by norm_num) le_rfl]
      apply le_antisymm
      · refine max_le (max_le le_rfl le_rfl) (max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_left _ _)
    · simp only [h0, h1, h3, ↓reduceIte]
      rw [htop2_4 (5 / (8 * p)) 1 1 1 (by linarith) (by norm_num) (by norm_num) (by norm_num)]
      apply le_antisymm
      · refine max_le (max_le le_rfl le_rfl) (max_le (max_le le_rfl (by linarith))
          (max_le (by linarith) (by linarith)))
      · exact le_max_of_le_left (le_max_left _ _)
  have hsupp0 : (inst.boxes 0).support = [(1 - p, 0), (p, 5 / (8 * p))] := rfl
  have hcost0 : (inst.boxes 0).cost = 1 / 2 := rfl
  have hsupp1 : (inst.boxes 1).support = [(1 / 2, 0), (1 / 2, 1)] := rfl
  have hcost1 : (inst.boxes 1).cost = 1 / 8 := rfl
  -- Bellman values on `{0}`, `{1}`, `{0, 1}` at `(anc = 1, sig ∈ {0, 1})`
  have hbell0 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) → (obs 1 = 0 ∨ obs 1 = 1) →
      bellmanV inst {0} obs =
        if obs 3 = 1 then 17 / 8 - p else if obs 1 = 1 then 17 / 8 - p else 13 / 8 := by
    intro obs h2 h3 h1
    have hev_a : ((inst.boxes 0).support.map fun pv =>
        pv.1 * bellmanV inst ∅ (Function.update obs 0 pv.2)).sum - (inst.boxes 0).cost =
        if obs 3 = 1 then 17 / 8 - p else if obs 1 = 1 then 17 / 8 - p else 9 / 8 := by
      rw [hsupp0, hcost0]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [bellmanV_empty, bellmanV_empty]
      rw [hstop_empty _ (by simp [h2]) (by simpa using h3) (Or.inl (by simp)) (by simpa using h1)]
      rw [hstop_empty _ (by simp [h2]) (by simpa using h3) (Or.inr (by simp)) (by simpa using h1)]
      simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp only [hne, ↓reduceIte]
      rcases h3 with h3v | h3v <;> rcases h1 with h1v | h1v <;> simp [h3v, h1v] <;>
        (field_simp; ring)
    rw [bellmanV_singleton, hstop0 obs h2 h3 h1, hev_a]
    rcases h3 with h3v | h3v <;> rcases h1 with h1v | h1v
    · simp [h3v, h1v]; norm_num
    · simp [h3v, h1v]; linarith
    · simp [h3v]; linarith
    · simp [h3v]; linarith
  have hbell1 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) → (obs 0 = 0 ∨ obs 0 = 5 / (8 * p)) →
      bellmanV inst {1} obs =
        if obs 0 = 5 / (8 * p) then 5 / (8 * p) + 1 else if obs 3 = 1 then 2 else 3 / 2 := by
    intro obs h2 h3 h0
    have hev_b : ((inst.boxes 1).support.map fun pv =>
        pv.1 * bellmanV inst ∅ (Function.update obs 1 pv.2)).sum - (inst.boxes 1).cost =
        if obs 0 = 5 / (8 * p) then 5 / (8 * p) + 7 / 8 else if obs 3 = 1 then 15 / 8 else 11 / 8 := by
      rw [hsupp1, hcost1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [bellmanV_empty, bellmanV_empty]
      rw [hstop_empty _ (by simp [h2]) (by simpa using h3) (by simpa using h0) (Or.inl (by simp))]
      rw [hstop_empty _ (by simp [h2]) (by simpa using h3) (by simpa using h0) (Or.inr (by simp))]
      simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      rcases h0 with h00 | h0p <;> rcases h3 with h30 | h31
      · have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
        simp [h00, h30, hne]; norm_num
      · have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
        simp [h00, h31, hne]; norm_num
      · simp [h0p]; ring
      · simp [h0p]; ring
    rw [bellmanV_singleton, hstop1 obs h2 h3 h0, hev_b]
    rcases h0 with h00 | h0p <;> rcases h3 with h30 | h31
    · have hne' : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp [h00, h30, hne']; norm_num
    · have hne' : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp [h00, h31, hne']; norm_num
    · simp [h0p]; norm_num
    · simp [h0p]; norm_num
  have hbell01_openA : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      ((inst.boxes 0).support.map fun pv =>
        pv.1 * bellmanV inst {1} (Function.update obs 0 pv.2)).sum -
        (inst.boxes 0).cost = if obs 3 = 0 then 13 / 8 - p / 2 else 17 / 8 - p := by
    intro obs h2 h3
    rw [hsupp0, hcost0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hbell1 _ (by simp [h2]) (by simpa using h3) (Or.inl (by simp)),
      hbell1 _ (by simp [h2]) (by simpa using h3) (Or.inr (by simp))]
    simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
    simp only [hne, ↓reduceIte]
    rcases h3 with h30 | h31
    · simp [h30]; field_simp; ring
    · simp [h31]; field_simp; ring
  have hbell01_openB : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      ((inst.boxes 1).support.map fun pv =>
        pv.1 * bellmanV inst {0} (Function.update obs 1 pv.2)).sum -
        (inst.boxes 1).cost = if obs 3 = 0 then 7 / 4 - p / 2 else 2 - p := by
    intro obs h2 h3
    rw [hsupp1, hcost1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hbell0 _ (by simp [h2]) (by simpa using h3) (Or.inl (by simp)),
      hbell0 _ (by simp [h2]) (by simpa using h3) (Or.inr (by simp))]
    simp only [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    rcases h3 with h30 | h31
    · simp [h30]; ring
    · simp [h31]; ring
  have hbell01 : ∀ (obs : Fin 4 → ℝ), obs 2 = 1 → (obs 3 = 0 ∨ obs 3 = 1) →
      bellmanV inst {0, 1} obs = if obs 3 = 0 then 7 / 4 - p / 2 else 17 / 8 - p := by
    intro obs h2 h3
    rw [bellmanV_pair inst (by decide : (0 : Fin 4) ≠ 1) obs,
      hstop01 obs h2 h3, hbell01_openA obs h2 h3, hbell01_openB obs h2 h3]
    rcases h3 with h30 | h31
    · simp [h30]
      refine le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl)) ?_
      exact le_max_of_le_right (le_max_right _ _)
    · simp [h31]
      refine le_antisymm (max_le (by linarith) (max_le le_rfl (by linarith))) ?_
      exact le_max_of_le_right (le_max_left _ _)
  -- Reduce every root policy via `pullBoxFront 2` and `pullBoxFront 3`
  have hred : ∀ (π : Policy 4 2 2 Finset.univ),
      ∃ (π0 π1 : Policy 4 2 2 {0, 1}),
        evalPolicy inst π (fun _ => 0) =
          (1 / 2 : ℝ) * evalPolicy inst π0 ![0, 0, 1, 0] +
          (1 / 2 : ℝ) * evalPolicy inst π1 ![0, 0, 1, 1] ∧
        (∀ ord, IsSingleOrder ord π →
          ∃ ord' : List (Fin 4), IsSingleOrder ord' π0 ∧ IsSingleOrder ord' π1) := by
    intro π
    have h2cost : (inst.boxes 2).cost = 0 := rfl
    have h3cost : (inst.boxes 3).cost = 0 := rfl
    have h2supp : (inst.boxes 2).support = [(1, 1)] := rfl
    have h3supp : (inst.boxes 3).support = [(1 / 2, 0), (1 / 2, 1)] := rfl
    have hstep1 := evalPolicy_pullBoxFront inst 2 h2cost π (Finset.mem_univ 2) (fun _ => 0)
    rw [h2supp] at hstep1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hstep1
    let π2 := pullBoxFront 2 π 1
    have h3mem : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)).erase 2 := by simp
    have hstep2 := evalPolicy_pullBoxFront inst 3 h3cost π2 h3mem (Function.update (fun _ => 0) 2 1)
    rw [h3supp] at hstep2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hstep2
    have her01 : ((Finset.univ : Finset (Fin 4)).erase 2).erase 3 = {0, 1} := by
      ext x; fin_cases x <;> simp
    have hu0 : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 0 = ![0, 0, 1, 0] := by
      ext x; fin_cases x <;> simp
    have hu1 : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 1 = ![0, 0, 1, 1] := by
      ext x; fin_cases x <;> simp
    refine ⟨castPolicy her01 (pullBoxFront 3 π2 0), castPolicy her01 (pullBoxFront 3 π2 1), ?_, ?_⟩
    · rw [hstep1, hstep2, evalPolicy_castPolicy, evalPolicy_castPolicy, hu0, hu1]
    · intro ord hord
      refine ⟨(ord.filter (· ≠ 2)).filter (· ≠ 3), ?_, ?_⟩
      · exact (isSingleOrder_castPolicy _ her01 _).mpr
          (isSingleOrder_pullBoxFront 3 _ _ 0 (isSingleOrder_pullBoxFront 2 ord π 1 hord))
      · exact (isSingleOrder_castPolicy _ her01 _).mpr
          (isSingleOrder_pullBoxFront 3 _ _ 1 (isSingleOrder_pullBoxFront 2 ord π 1 hord))
  -- Explicit attaining `V_2` policy (first open 2, 3, then if 3=0 open 1 and 0 on B=1, else open 0)
  have hV_ge : 31 / 16 - 3 * p / 4 ≤ optV inst := by
    have her01 : (((Finset.univ : Finset (Fin 4)).erase 2).erase 3) = {0, 1} := by
      ext x; fin_cases x <;> simp
    let π_x1 : Policy 4 2 2 {0, 1} :=
      .inspect 0 (by simp) fun v =>
        if hv : v = 5 / (8 * p) then
          .stop {0, 2} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
        else
          .stop {2, 3} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
    let π_x0 : Policy 4 2 2 {0, 1} := fourBoxEx_x0 p
    let π_opt : Policy 4 2 2 Finset.univ :=
      .inspect 2 (Finset.mem_univ 2) fun _ =>
        .inspect 3 (by simp) fun x =>
          castPolicy her01.symm (if x = 0 then π_x0 else π_x1)
    have hval_x1 : evalPolicy inst π_x1 ![0, 0, 1, 1] = 17 / 8 - p := by
      dsimp only [π_x1]
      simp only [evalPolicy]
      rw [hsupp0, hcost0]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hne : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp only [hne, ↓reduceDIte, evalPolicy, Finset.sum_empty, add_zero,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      simp [Function.update]
      field_simp; ring
    have hval_x0 : evalPolicy inst π_x0 ![0, 0, 1, 0] = 7 / 4 - p / 2 := by
      dsimp only [π_x0, fourBoxEx_x0]
      simp only [evalPolicy]
      rw [hsupp1, hcost1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hne10 : (0 : ℝ) ≠ 1 := by norm_num
      have hne0p : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp only [hne10, ↓reduceDIte, evalPolicy]
      rw [hsupp0, hcost0]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hne0p, ↓reduceDIte, evalPolicy, Finset.sum_empty,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_singleton]
      simp [Function.update, hmean0]
      field_simp; ring
    have hsupp2 : (inst.boxes 2).support = [(1, 1)] := rfl
    have hcost2 : (inst.boxes 2).cost = 0 := rfl
    have hsupp3 : (inst.boxes 3).support = [(1 / 2, 0), (1 / 2, 1)] := rfl
    have hcost3 : (inst.boxes 3).cost = 0 := rfl
    have hval_opt : evalPolicy inst π_opt (fun _ => 0) = 31 / 16 - 3 * p / 4 := by
      dsimp only [π_opt]
      simp only [evalPolicy]
      rw [hsupp2, hcost2, hsupp3, hcost3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, sub_zero]
      have h0eq : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 0 = ![0, 0, 1, 0] := by
        ext x; fin_cases x <;> simp
      have h1eq : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 1 = ![0, 0, 1, 1] := by
        ext x; fin_cases x <;> simp
      have h1cond : ¬ ((1 : ℝ) = 0) := by norm_num
      rw [evalPolicy_castPolicy, evalPolicy_castPolicy, h0eq, h1eq]
      simp only [↓reduceIte, h1cond, hval_x0, hval_x1]
      ring
    rw [← hval_opt]
    exact evalPolicy_le_bellmanV inst π_opt (fun _ => 0)
  have hV_le : optV inst ≤ 31 / 16 - 3 * p / 4 := by
    obtain ⟨π_opt, hπ_opt⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
    unfold optV
    rw [← hπ_opt]
    obtain ⟨π0, π1, hred_eq, _⟩ := hred π_opt
    rw [hred_eq]
    have h0 := (evalPolicy_le_bellmanV inst π0 ![0, 0, 1, 0]).trans_eq
      (hbell01 ![0, 0, 1, 0] rfl (Or.inl rfl))
    have h1 := (evalPolicy_le_bellmanV inst π1 ![0, 0, 1, 1]).trans_eq
      (hbell01 ![0, 0, 1, 1] rfl (Or.inr rfl))
    have h0eq : (if (![0, 0, 1, 0] : Fin 4 → ℝ) 3 = 0 then 7 / 4 - p / 2 else 17 / 8 - p) = 7 / 4 - p / 2 := by
      simp
    have h1eq : (if (![0, 0, 1, 1] : Fin 4 → ℝ) 3 = 0 then 7 / 4 - p / 2 else 17 / 8 - p) = 17 / 8 - p := by
      simp
    rw [h0eq] at h0; rw [h1eq] at h1
    linarith
  refine ⟨le_antisymm hV_le hV_ge, ?_, ?_⟩
  · -- Explicit `O_1` policy with order `[2, 3, 1, 0]` achieving `15/8 - p/4`
    have her01 : (((Finset.univ : Finset (Fin 4)).erase 2).erase 3) = {0, 1} := by
      ext x; fin_cases x <;> simp
    let π_x0 : Policy 4 2 2 {0, 1} := fourBoxEx_x0 p
    let π_x1 : Policy 4 2 2 {0, 1} :=
      .stop {2, 3} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
    let π_B : Policy 4 2 2 Finset.univ :=
      .inspect 2 (Finset.mem_univ 2) fun _ =>
        .inspect 3 (by simp) fun x =>
          castPolicy her01.symm (if x = 0 then π_x0 else π_x1)
    have hord_x0 : IsSingleOrder [2, 3, 1, 0] π_x0 := by
      dsimp only [π_x0, fourBoxEx_x0]
      refine ⟨by simp [firstLive], fun v => ?_⟩
      by_cases hv : v = 1
      · simp only [hv, ↓reduceDIte]
        refine ⟨by simp [firstLive], fun w => ?_⟩
        by_cases hw : w = 5 / (8 * p) <;> simp [hw, IsSingleOrder]
      · simp [hv, IsSingleOrder]
    have hord_B : IsSingleOrder [2, 3, 1, 0] π_B := by
      refine ⟨by simp [firstLive],
        fun _ => ⟨by simp [firstLive], fun x => ?_⟩⟩
      rw [isSingleOrder_castPolicy]
      by_cases hx : x = 0
      · simp [hx, hord_x0]
      · simp [hx, π_x1, IsSingleOrder]
    have hval_x0 : evalPolicy inst π_x0 ![0, 0, 1, 0] = 7 / 4 - p / 2 := by
      dsimp only [π_x0, fourBoxEx_x0]
      simp only [evalPolicy]
      rw [hsupp1, hcost1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hne10 : (0 : ℝ) ≠ 1 := by norm_num
      have hne0p : (0 : ℝ) ≠ 5 / (8 * p) := ne_of_lt (by positivity)
      simp only [hne10, ↓reduceDIte, evalPolicy]
      rw [hsupp0, hcost0]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hne0p, ↓reduceDIte, evalPolicy, Finset.sum_empty,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_singleton]
      simp [Function.update, hmean0]
      field_simp; ring
    have hval_x1 : evalPolicy inst π_x1 ![0, 0, 1, 1] = 2 := by
      simp [π_x1, evalPolicy, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num
    have hsupp2 : (inst.boxes 2).support = [(1, 1)] := rfl
    have hcost2 : (inst.boxes 2).cost = 0 := rfl
    have hsupp3 : (inst.boxes 3).support = [(1 / 2, 0), (1 / 2, 1)] := rfl
    have hcost3 : (inst.boxes 3).cost = 0 := rfl
    have hval_B : evalPolicy inst π_B (fun _ => 0) = 15 / 8 - p / 4 := by
      dsimp only [π_B]
      simp only [evalPolicy]
      rw [hsupp2, hcost2, hsupp3, hcost3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, sub_zero]
      have h0eq : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 0 = ![0, 0, 1, 0] := by
        ext x; fin_cases x <;> simp
      have h1eq : Function.update (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 1) 3 1 = ![0, 0, 1, 1] := by
        ext x; fin_cases x <;> simp
      have h1cond : ¬ ((1 : ℝ) = 0) := by norm_num
      rw [evalPolicy_castPolicy, evalPolicy_castPolicy, h0eq, h1eq]
      simp only [↓reduceIte, h1cond, hval_x0, hval_x1]
      ring
    exact ⟨[2, 3, 1, 0], π_B, hord_B, hval_B⟩
  · -- Universal `O_1` upper bound `≤ 15/8 - p/4`
    exact one_order_upper_O1_ub p hp0 hp8 inst hstop01 hbell01_openA hbell01_openB hbell01 hred

/-- Parametric 3-box family showing `Committing / V_2 → 8/9` and `400/449` at `p = 1/100`. -/
theorem committing_upper_family (p : ℝ) (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    let boxA : Box := ⟨1 / 2, [(1 - p, 0), (p, 1 / p)], by norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; linarith; simp at h; rw [h]; linarith,
      fun pv hpv => by
        rcases List.mem_cons.mp hpv with rfl | h
        · exact le_rfl
        · simp at h; rw [h]; positivity,
      by simp⟩
    let boxAnc : Box := ⟨0, [(1, 1)], le_rfl,
      fun pv hpv => by simp at hpv; rw [hpv]; norm_num,
      fun pv hpv => by simp at hpv; rw [hpv]; norm_num,
      by simp⟩
    let boxSig : Box := ⟨0, [(1 / 2, 0), (1 / 2, 1)], le_rfl,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      fun pv hpv => by rcases List.mem_cons.mp hpv with rfl | h; norm_num; simp at h; rw [h]; norm_num,
      by simp; norm_num⟩
    let inst : Instance 3 := ⟨![boxA, boxAnc, boxSig], 2, 2, by decide, by decide⟩
    optV inst = 9 / 4 - p / 2 ∧
    (∃ I : Finset (Fin 3), ∃ π : Policy 3 2 2 Finset.univ,
      IsCommitting I π ∧ evalPolicy inst π (fun _ => 0) = 2) ∧
    (∀ I : Finset (Fin 3), ∀ π : Policy 3 2 2 Finset.univ,
      IsCommitting I π → evalPolicy inst π (fun _ => 0) ≤ 2) := by
  intro boxA boxAnc boxSig inst
  have hmeanA : boxA.mean = 1 := by
    simp only [Box.mean, boxA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    field_simp; ring
  have hmeanAnc : boxAnc.mean = 1 := by simp [Box.mean, boxAnc]
  have hmeanSig : boxSig.mean = 1 / 2 := by simp [Box.mean, boxSig]
  have hk2 : inst.k = 2 := rfl
  have hmean0 : (inst.boxes 0).mean = 1 := hmeanA
  have hmean1 : (inst.boxes 1).mean = 1 := hmeanAnc
  have htop2_3 := topKSum2_three
  have hstop_empty : ∀ obs : Fin 3 → ℝ, obs 1 = 1 → (obs 2 = 0 ∨ obs 2 = 1) →
      (obs 0 = 0 ∨ obs 0 = 1 / p) →
      stopVal inst ∅ obs =
        if obs 0 = 1 / p then 1 / p + 1 else if obs 2 = 1 then 2 else 1 := by
    intro obs h1 h2 h0
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ (∅ : Finset (Fin 3))).toList.Perm [0, 1, 2] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    simp only [Finset.toList_empty, List.map_nil, List.append_nil]
    rw [topKSum_perm (k := 2) (hO.map obs)]
    simp only [List.map_cons, List.map_nil, h1]
    have h1p : 1 / p > 2 := by
      have : 2 * p < 1 := by linarith
      rw [gt_iff_lt, lt_div_iff₀ hp0]; linarith
    have hne : (0 : ℝ) ≠ 1 / p := ne_of_lt (by positivity)
    rcases h0 with h00 | h0p <;> rcases h2 with h20 | h21
    · simp only [h00, h20, hne, ↓reduceIte]
      have h01 : ¬ ((0 : ℝ) = 1) := by norm_num
      simp only [h01, ↓reduceIte]
      rw [htop2_3 0 1 0 (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h00, h21, hne, ↓reduceIte]
      rw [htop2_3 0 1 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [h0p, h20, ↓reduceIte]
      rw [htop2_3 (1 / p) 1 0 (by positivity) (by norm_num) le_rfl]
      apply le_antisymm (max_le le_rfl (max_le (by linarith) (by linarith))) (le_max_left _ _)
    · simp only [h0p, h21, ↓reduceIte]
      rw [htop2_3 (1 / p) 1 1 (by positivity) (by norm_num) (by norm_num)]
      apply le_antisymm (max_le le_rfl (max_le le_rfl (by linarith))) (le_max_left _ _)
  have hstop0 : ∀ obs : Fin 3 → ℝ, obs 1 = 1 → (obs 2 = 0 ∨ obs 2 = 1) →
      stopVal inst {0} obs = 2 := by
    intro obs h1 h2
    rw [stopVal_eq_topKSum_of_hhk inst rfl, hk2]
    have hO : (Finset.univ \ ({0} : Finset (Fin 3))).toList.Perm [1, 2] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    have hC : ({0} : Finset (Fin 3)).toList.Perm [0] := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)]
      intro x; fin_cases x <;> simp
    rw [topKSum_perm (k := 2) (List.Perm.append (hO.map obs) (hC.map fun j => (inst.boxes j).mean))]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, h1, hmean0]
    rcases h2 with h20 | h21
    · rw [h20, htop2_3 1 0 1 (by norm_num) le_rfl (by norm_num)]; norm_num
    · rw [h21, htop2_3 1 1 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hsupp0 : (inst.boxes 0).support = [(1 - p, 0), (p, 1 / p)] := rfl
  have hcost0 : (inst.boxes 0).cost = 1 / 2 := rfl
  have hsupp1 : (inst.boxes 1).support = [(1, 1)] := rfl
  have hcost1 : (inst.boxes 1).cost = 0 := rfl
  have hsupp2 : (inst.boxes 2).support = [(1 / 2, 0), (1 / 2, 1)] := rfl
  have hcost2 : (inst.boxes 2).cost = 0 := rfl
  have hev0 : ∀ obs : Fin 3 → ℝ, obs 1 = 1 → (obs 2 = 0 ∨ obs 2 = 1) →
      ((inst.boxes 0).support.map fun pv =>
        pv.1 * bellmanV inst ∅ (Function.update obs 0 pv.2)).sum - (inst.boxes 0).cost =
        if obs 2 = 0 then 3 / 2 else 5 / 2 - p := by
    intro obs h1 h2
    rw [hsupp0, hcost0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [bellmanV_empty, bellmanV_empty]
    rw [hstop_empty _ (by simp [h1]) (by simpa using h2) (Or.inl (by simp)),
      hstop_empty _ (by simp [h1]) (by simpa using h2) (Or.inr (by simp))]
    simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have hne : (0 : ℝ) ≠ 1 / p := ne_of_lt (by positivity)
    simp only [hne, ↓reduceIte]
    rcases h2 with h20 | h21
    · simp [h20]; field_simp; ring
    · simp [h21]; field_simp; ring
  have hbell0 : ∀ obs : Fin 3 → ℝ, obs 1 = 1 → (obs 2 = 0 ∨ obs 2 = 1) →
      bellmanV inst {0} obs = if obs 2 = 0 then 2 else 5 / 2 - p := by
    intro obs h1 h2
    rw [bellmanV_singleton, hstop0 obs h1 h2, hev0 obs h1 h2]
    rcases h2 with h2v | h2v <;> simp [h2v] <;> linarith
  have hred : ∀ π : Policy 3 2 2 Finset.univ,
      ∃ π0 π1 : Policy 3 2 2 {0},
        evalPolicy inst π (fun _ => 0) =
          (1 / 2 : ℝ) * evalPolicy inst π0 ![0, 1, 0] +
          (1 / 2 : ℝ) * evalPolicy inst π1 ![0, 1, 1] ∧
        (∀ I : Finset (Fin 3), IsCommitting I π → (0 : Fin 3) ∈ I →
          IsCommitting I π0 ∧ IsCommitting I π1) := by
    intro π
    have h1cost : (inst.boxes 1).cost = 0 := rfl
    have h2cost : (inst.boxes 2).cost = 0 := rfl
    have hstep1 := evalPolicy_pullBoxFront inst 1 h1cost π (Finset.mem_univ 1) (fun _ => 0)
    rw [hsupp1] at hstep1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hstep1
    let π1 := pullBoxFront 1 π 1
    have h2mem : (2 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)).erase 1 := by simp
    have hstep2 := evalPolicy_pullBoxFront inst 2 h2cost π1 h2mem (Function.update (fun _ => 0) 1 1)
    rw [hsupp2] at hstep2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hstep2
    have her0 : ((Finset.univ : Finset (Fin 3)).erase 1).erase 2 = {0} := by
      ext x; fin_cases x <;> simp
    have hu0 : Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 1 1) 2 0 = ![0, 1, 0] := by
      ext x; fin_cases x <;> simp
    have hu1 : Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 1 1) 2 1 = ![0, 1, 1] := by
      ext x; fin_cases x <;> simp
    have hcomm_pull : ∀ (s : Fin 3) (I : Finset (Fin 3)) (h0I : (0 : Fin 3) ∈ I) (hs : s ≠ 0),
        ∀ {U : Finset (Fin 3)} (π' : Policy 3 2 2 U) (v : ℝ),
          IsCommitting I π' → IsCommitting I (pullBoxFront s π' v) := by
      intro s I h0I hs U π' v hπ'
      induction π' with
      | stop So Sc ho hc hh ht =>
          dsimp only [pullBoxFront]
          split_ifs with hsc
          · intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              (Finset.mem_sdiff.mp (hπ' (Finset.erase_subset _ _ hx))).2⟩
          · exact hπ'
      | inspect i hi cont ih =>
          dsimp only [pullBoxFront]
          split_ifs with his
          · subst his
            exact hπ'.2 v
          · refine ⟨hπ'.1, fun w => ?_⟩
            have hcast : ∀ {A B : Finset (Fin 3)} (hAB : A = B) (ρ : Policy 3 2 2 A),
                IsCommitting I (hAB ▸ ρ) ↔ IsCommitting I ρ := fun hAB _ => by subst hAB; rfl
            rw [hcast]
            exact ih w (hπ'.2 w)
    refine ⟨castPolicy her0 (pullBoxFront 2 π1 0), castPolicy her0 (pullBoxFront 2 π1 1), ?_, ?_⟩
    · rw [hstep1, hstep2, evalPolicy_castPolicy, evalPolicy_castPolicy, hu0, hu1]
    · intro I hcomm h0I
      have hcast : ∀ {A B : Finset (Fin 3)} (hAB : A = B) (ρ : Policy 3 2 2 A),
          IsCommitting I (castPolicy hAB ρ) ↔ IsCommitting I ρ := fun hAB _ => by subst hAB; rfl
      constructor
      · exact (hcast her0 _).mpr
          (hcomm_pull 2 I h0I (by decide) π1 0 (hcomm_pull 1 I h0I (by decide) π 1 hcomm))
      · exact (hcast her0 _).mpr
          (hcomm_pull 2 I h0I (by decide) π1 1 (hcomm_pull 1 I h0I (by decide) π 1 hcomm))
  have hV_ge : 9 / 4 - p / 2 ≤ optV inst := by
    have her0 : (((Finset.univ : Finset (Fin 3)).erase 1).erase 2) = {0} := by
      ext x; fin_cases x <;> simp
    let π_x0 : Policy 3 2 2 {0} :=
      .stop {1} {0} (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
    let π_x1 : Policy 3 2 2 {0} :=
      .inspect 0 (by simp) fun w =>
        if hw : w = 1 / p then
          .stop {0, 1} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
        else
          .stop {1, 2} ∅ (by intro x; fin_cases x <;> simp) (by simp) (by simp) (by simp)
    let π_opt : Policy 3 2 2 Finset.univ :=
      .inspect 1 (Finset.mem_univ 1) fun _ =>
        .inspect 2 (by simp) fun x =>
          castPolicy her0.symm (if x = 0 then π_x0 else π_x1)
    have hval0 : evalPolicy inst π_x0 ![0, 1, 0] = 2 := by
      simp [π_x0, evalPolicy, hmean0]
      norm_num
    have hval1 : evalPolicy inst π_x1 ![0, 1, 1] = 5 / 2 - p := by
      dsimp only [π_x1]
      simp only [evalPolicy]
      rw [hsupp0, hcost0]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hne : (0 : ℝ) ≠ 1 / p := ne_of_lt (by positivity)
      simp only [hne, ↓reduceDIte, evalPolicy, Finset.sum_empty, add_zero,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp [Function.update]
      field_simp; ring
    have hval : evalPolicy inst π_opt (fun _ => 0) = 9 / 4 - p / 2 := by
      dsimp only [π_opt]
      simp only [evalPolicy]
      rw [hsupp1, hcost1, hsupp2, hcost2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, sub_zero]
      have hu0 : Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 1 1) 2 0 = ![0, 1, 0] := by
        ext x; fin_cases x <;> simp
      have hu1 : Function.update (Function.update (fun _ : Fin 3 => (0 : ℝ)) 1 1) 2 1 = ![0, 1, 1] := by
        ext x; fin_cases x <;> simp
      have h1cond : ¬ ((1 : ℝ) = 0) := by norm_num
      rw [evalPolicy_castPolicy, evalPolicy_castPolicy, hu0, hu1]
      simp only [↓reduceIte, h1cond, hval0, hval1]
      ring
    rw [← hval]
    exact evalPolicy_le_bellmanV inst π_opt (fun _ => 0)
  have hV_le : optV inst ≤ 9 / 4 - p / 2 := by
    obtain ⟨π_opt, hπ_opt⟩ := bellmanV_attained inst Finset.univ (fun _ => 0)
    unfold optV
    rw [← hπ_opt]
    obtain ⟨π0, π1, hred_eq, _⟩ := hred π_opt
    rw [hred_eq]
    have h0 := (evalPolicy_le_bellmanV inst π0 ![0, 1, 0]).trans_eq (hbell0 ![0, 1, 0] rfl (Or.inl rfl))
    have h1 := (evalPolicy_le_bellmanV inst π1 ![0, 1, 1]).trans_eq (hbell0 ![0, 1, 1] rfl (Or.inr rfl))
    have h0eq : (if (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 then 2 else 5 / 2 - p) = 2 := by simp
    have h1eq : (if (![0, 1, 1] : Fin 3 → ℝ) 2 = 0 then 2 else 5 / 2 - p) = 5 / 2 - p := by simp
    rw [h0eq] at h0; rw [h1eq] at h1
    linarith
  refine ⟨le_antisymm hV_le hV_ge, ?_, ?_⟩
  · -- `I = ∅` achieves `2` immediately
    let π_c : Policy 3 2 2 Finset.univ :=
      .stop ∅ {0, 1} (by simp) (by simp) (by simp) (by simp)
    refine ⟨∅, π_c, by simp [IsCommitting, π_c], ?_⟩
    simp [π_c, evalPolicy, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hmean0, hmean1]
    norm_num
  · intro I π hcomm
    by_cases h0I : (0 : Fin 3) ∈ I
    · obtain ⟨π0, π1, hred_eq, hred_c⟩ := hred π
      obtain ⟨hc0, hc1⟩ := hred_c I hcomm h0I
      rw [hred_eq]
      have hcomm_0_le : ∀ (π' : Policy 3 2 2 {0}) (obs : Fin 3 → ℝ),
          IsCommitting I π' → obs 1 = 1 → (obs 2 = 0 ∨ obs 2 = 1) →
          evalPolicy inst π' obs ≤ if obs 2 = 0 then 3 / 2 else 5 / 2 - p := by
        intro π' obs hπ' h1 h2
        cases π' with
        | stop So Sc ho hc hh ht =>
            have h0Sc : (0 : Fin 3) ∉ Sc := fun h => (Finset.mem_sdiff.mp (hπ' h)).2 h0I
            have hSc_empty : Sc = ∅ := by
              ext x; constructor
              · intro hx
                have := hc hx
                simp only [Finset.mem_singleton] at this
                subst this; exact False.elim (h0Sc hx)
              · intro hx; cases hx
            simp only [evalPolicy, hSc_empty, Finset.sum_empty, add_zero]
            have hSo_sub : So ⊆ {1, 2} := by
              intro x hx
              have := ho hx
              fin_cases x <;> simp at this ⊢
            have hle_sum : ∑ i ∈ So, obs i ≤ 2 := by
              calc ∑ i ∈ So, obs i ≤ ∑ i ∈ ({1, 2} : Finset (Fin 3)), obs i := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hSo_sub
                    intro i hi _
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                    rcases hi with rfl | rfl
                    · simp [h1]
                    · rcases h2 with h2v | h2v <;> simp [h2v]
                _ = obs 1 + obs 2 := Finset.sum_pair (by decide)
                _ ≤ 2 := by rcases h2 with h20 | h21 <;> linarith
            rcases h2 with h20 | h21
            · rw [h20]
              simp only [↓reduceIte]
              calc ∑ i ∈ So, obs i ≤ ∑ i ∈ ({1, 2} : Finset (Fin 3)), obs i := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hSo_sub
                    intro i hi _
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                    rcases hi with rfl | rfl <;> simp [h1, h20]
                _ = obs 1 + obs 2 := Finset.sum_pair (by decide)
                _ = 1 := by linarith
                _ ≤ 3 / 2 := by norm_num
            · have hne2 : obs 2 ≠ 0 := by linarith
              simp only [hne2, ↓reduceIte]
              linarith
        | inspect i hi cont =>
            have hi0 : i = 0 := by simpa using hi
            subst hi0
            simp only [evalPolicy]
            have hsub : ((inst.boxes 0).support.map fun pv =>
                pv.1 * evalPolicy inst (cont pv.2) (Function.update obs 0 pv.2)).sum -
                (inst.boxes 0).cost ≤
                ((inst.boxes 0).support.map fun pv =>
                  pv.1 * bellmanV inst (({0} : Finset (Fin 3)).erase 0) (Function.update obs 0 pv.2)).sum -
                  (inst.boxes 0).cost := by
              apply sub_le_sub_right
              apply list_sum_map_le
              intro pv hpv
              exact mul_le_mul_of_nonneg_left (evalPolicy_le_bellmanV inst (cont pv.2) _)
                ((inst.boxes 0).prob_nonneg pv hpv)
            exact hsub.trans_eq (by
              have her0 : ({0} : Finset (Fin 3)).erase 0 = ∅ := by ext x; simp
              rw [her0]; exact hev0 obs h1 h2)
      have h0 := hcomm_0_le π0 ![0, 1, 0] hc0 rfl (Or.inl rfl)
      have h1 := hcomm_0_le π1 ![0, 1, 1] hc1 rfl (Or.inr rfl)
      have h0eq : (if (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 then 3 / 2 else 5 / 2 - p) = 3 / 2 := by simp
      have h1eq : (if (![0, 1, 1] : Fin 3 → ℝ) 2 = 0 then 3 / 2 else 5 / 2 - p) = 5 / 2 - p := by simp
      rw [h0eq] at h0; rw [h1eq] at h1
      linarith
    · -- `0 ∉ I`: `π` never inspects `0`, and all boxes in `{1, 2}` and all means are `≤ 1`
      have hbound : ∀ {U : Finset (Fin 3)} (π' : Policy 3 2 2 U) (obs : Fin 3 → ℝ),
          IsCommitting I π' → (∀ x ∉ U, obs x ≤ 1) → evalPolicy inst π' obs ≤ 2 := by
        intro U π' obs hπ' hobs
        induction π' generalizing obs with
        | stop So Sc ho hc hh ht =>
            simp only [evalPolicy]
            have hSo_le : ∀ i ∈ So, obs i ≤ 1 := fun i hi => hobs i (Finset.mem_sdiff.mp (ho hi)).2
            have hSc_le : ∀ j ∈ Sc, (inst.boxes j).mean ≤ 1 := by
              intro j _
              fin_cases j
              · simp [inst, hmeanA]
              · simp [inst, hmeanAnc]
              · simp [inst, hmeanSig]; norm_num
            calc ∑ i ∈ So, obs i + ∑ j ∈ Sc, (inst.boxes j).mean
                ≤ ∑ _i ∈ So, (1 : ℝ) + ∑ _j ∈ Sc, (1 : ℝ) :=
                  add_le_add (Finset.sum_le_sum hSo_le) (Finset.sum_le_sum hSc_le)
              _ = ((So.card + Sc.card : ℕ) : ℝ) := by simp
              _ ≤ 2 := by exact_mod_cast ht
        | inspect i hi cont ih =>
            have hi0 : i ≠ 0 := fun h => h0I (h ▸ hπ'.1)
            have hi12 : ∀ pv ∈ (inst.boxes i).support, pv.2 ≤ 1 := by
              intro pv hpv
              fin_cases i
              · exact False.elim (hi0 rfl)
              · simp [inst, boxAnc] at hpv; rw [hpv]
              · simp [inst, boxSig] at hpv; rcases hpv with rfl | rfl <;> norm_num
            have hih : ∀ pv ∈ (inst.boxes i).support,
                evalPolicy inst (cont pv.2) (Function.update obs i pv.2) ≤ 2 := by
              intro pv hpv
              apply ih pv.2 (Function.update obs i pv.2) (hπ'.2 pv.2)
              intro x hx
              by_cases hxi : x = i
              · subst hxi; simp [hi12 pv hpv]
              · rw [Function.update_of_ne hxi]
                exact hobs x (fun h => hx (Finset.mem_erase.mpr ⟨hxi, h⟩))
            simp only [evalPolicy]
            have hmap : ((inst.boxes i).support.map fun pv =>
                pv.1 * evalPolicy inst (cont pv.2) (Function.update obs i pv.2)).sum ≤
                ((inst.boxes i).support.map fun pv => pv.1 * 2).sum := by
              apply list_sum_map_le
              intro pv hpv
              exact mul_le_mul_of_nonneg_left (hih pv hpv) ((inst.boxes i).prob_nonneg pv hpv)
            have hconst : ((inst.boxes i).support.map fun pv => pv.1 * (2 : ℝ)).sum =
                ((inst.boxes i).support.map Prod.fst).sum * 2 := by
              induction (inst.boxes i).support with
              | nil => simp
              | cons _ _ iht => simp only [List.map_cons, List.sum_cons, iht]; ring
            rw [hconst, (inst.boxes i).prob_sum, one_mul] at hmap
            linarith [(inst.boxes i).cost_nonneg]
      exact hbound π (fun _ => 0) hcomm (fun x hx => by simp at hx)


end
end MultiPandora

#print axioms MultiPandora.Box.mean_nonneg
#print axioms MultiPandora.topKSum_ge_subset
#print axioms MultiPandora.topKSum_attained
#print axioms MultiPandora.topKSum_nonneg
#print axioms MultiPandora.list_sum_map_le
#print axioms MultiPandora.stopVal_ge
#print axioms MultiPandora.stopVal_attained
#print axioms MultiPandora.evalPolicy_le_bellmanV
#print axioms MultiPandora.bellmanV_attained
#print axioms MultiPandora.firstLive_mem
#print axioms MultiPandora.evalRandPolicy_le_bound
#print axioms MultiPandora.evalO1_le_bellmanO1
#print axioms MultiPandora.evalO2_le_bellmanO2
#print axioms MultiPandora.sampleList_mono
#print axioms MultiPandora.sampleList_add
#print axioms MultiPandora.sampleList_smul
#print axioms MultiPandora.sampleList_const
#print axioms MultiPandora.sortedMeanIdx_pairwise
#print axioms MultiPandora.sortedMeanIdx_perm
#print axioms MultiPandora.pairwise_getElem_antitone
#print axioms MultiPandora.sublist_getElem_le
#print axioms MultiPandora.list_map_sum_eq_range
#print axioms MultiPandora.sublist_drop_take_sum_le
#print axioms MultiPandora.eval_sub_truncateClosed
#print axioms MultiPandora.budget_diff_le
#print axioms MultiPandora.topMeanSum_le_optV
#print axioms MultiPandora.tail_mul_le_top
#print axioms MultiPandora.budget_ratio_ge
#print axioms MultiPandora.evalPolicy_unitCost2_le
#print axioms MultiPandora.budget_ratio_tight
#print axioms MultiPandora.le_listMax
#print axioms MultiPandora.listMax_nonneg
#print axioms MultiPandora.exists_resVal
#print axioms MultiPandora.sub_clippedCap_le_max_sub
#print axioms MultiPandora.evalPolicy_le_evalCapped_aux
#print axioms MultiPandora.evalPolicy_le_evalCapped
#print axioms MultiPandora.runPolicy_spec
#print axioms MultiPandora.sampleList_swap
#print axioms MultiPandora.sampleList_perm
#print axioms MultiPandora.sampleList_erase_eq
#print axioms MultiPandora.sampleList_congr_unused
#print axioms MultiPandora.sampleList_congr_eq_on
#print axioms MultiPandora.evalCapped_eq_sampleList
#print axioms MultiPandora.count_filter_eq_card_finset
#print axioms MultiPandora.topKSum_weitzman_step
#print axioms MultiPandora.inlApp_inj
#print axioms MultiPandora.inrApp_inj
#print axioms MultiPandora.topKSum_append_le_of_nonpos
#print axioms MultiPandora.topKSum_append_le_of_many_gt
#print axioms MultiPandora.perm_equiv
#print axioms MultiPandora.topKSum_perm
#print axioms MultiPandora.topKSum_split_union
#print axioms MultiPandora.evalPolicy_weitzmanStopPol
#print axioms MultiPandora.firstLive_sdiff_eq
#print axioms MultiPandora.weitzmanPolicy_isFixedReserve
#print axioms MultiPandora.firstLive_max_resVal
#print axioms MultiPandora.weitzmanPolicy_ge_sampleList
#print axioms MultiPandora.sampleList_sum
#print axioms MultiPandora.mul_choose_eq_choose_mul
#print axioms MultiPandora.choose_symm_le
#print axioms MultiPandora.card_powersetCard_filter_mem
#print axioms MultiPandora.card_powersetCard_filter_notMem
#print axioms MultiPandora.topKSum_R_union_ge
#print axioms MultiPandora.fixed_reserve_ge
#print axioms MultiPandora.runPolicy_isCommitting
#print axioms MultiPandora.fixed_reserve_tight
#print axioms MultiPandora.evalPolicy_IsFixedSample_le
#print axioms MultiPandora.binExpSum_succ
#print axioms MultiPandora.binExpSum_const
#print axioms MultiPandora.binExpSum_linear
#print axioms MultiPandora.binExpSum_mono
#print axioms MultiPandora.sampleList_mono_supp
#print axioms MultiPandora.sampleList_binExp
#print axioms MultiPandora.eval_greedyBinPolicy
#print axioms MultiPandora.one_sub_inv_pow_le_half
#print axioms MultiPandora.one_sub_inv_pow_ge_quarter
#print axioms MultiPandora.descFactorial_ge_half_pow
#print axioms MultiPandora.binInst_sampleList_stopVal_le
#print axioms MultiPandora.fixed_sample_inf_zero
#print axioms MultiPandora.O1_ge_half_Vh
#print axioms MultiPandora.topKSum_split_union_full
#print axioms MultiPandora.evalPolicy_weitzmanCommitStopPol
#print axioms MultiPandora.weitzmanCommitPolicy_isCommitting_and_singleOrder
#print axioms MultiPandora.weitzmanCommitPolicy_ge_sampleList
#print axioms MultiPandora.committing_le_O1
#print axioms MultiPandora.correlation_gap_two
#print axioms MultiPandora.layerIntervals_nonneg
#print axioms MultiPandora.layerIntervals_snd_ge
#print axioms MultiPandora.layerIntervals_sum
#print axioms MultiPandora.topKSum2_layer_cake
#print axioms MultiPandora.bernMin2_ge2
#print axioms MultiPandora.bernMin2_one
#print axioms MultiPandora.bernMin2_zero_fin
#print axioms MultiPandora.bernMin2_mono_s
#print axioms MultiPandora.bernMin2_mono
#print axioms MultiPandora.sampleList_prob_range
#print axioms MultiPandora.sampleList_insp_cap_le
#print axioms MultiPandora.mixExpect_congr_unused_obs
#print axioms MultiPandora.mixExpect_congr
#print axioms MultiPandora.mixExpect_add
#print axioms MultiPandora.mixExpect_smul
#print axioms MultiPandora.mixExpect_sum_list
#print axioms MultiPandora.mixExpect_subset_range
#print axioms MultiPandora.exists_of_mixExpect_le
#print axioms MultiPandora.mixExpect_congr_eq_on
#print axioms MultiPandora.mixExpect_eq_sampleList
#print axioms MultiPandora.yCommit_le_one
#print axioms MultiPandora.mixExpect_layer_eq_bernMin2
#print axioms MultiPandora.committing_ge_one_sub_two_exp_neg_two
#print axioms MultiPandora.orders_ge_one_sub_two_exp_neg_two
#print axioms MultiPandora.evalPolicy_cast
#print axioms MultiPandora.firstLive_filter_ne
#print axioms MultiPandora.firstLive_erase_ne
#print axioms MultiPandora.isSingleOrder_cast
#print axioms MultiPandora.isTwoOrder_cast
#print axioms MultiPandora.isMenuOrders_cast
#print axioms MultiPandora.isSingleOrder_filter_ne
#print axioms MultiPandora.isTwoOrder_filter_ne
#print axioms MultiPandora.isMenuOrders_filter_ne
#print axioms MultiPandora.evalPolicy_pullBoxFront
#print axioms MultiPandora.isSingleOrder_pullBoxFront
#print axioms MultiPandora.isTwoOrder_pullBoxFront
#print axioms MultiPandora.isMenuOrders_pullBoxFront
#print axioms MultiPandora.stopVal_eq_topKSum_of_hhk
#print axioms MultiPandora.bellmanV_empty
#print axioms MultiPandora.bellmanV_singleton
#print axioms MultiPandora.bellmanV_pair
#print axioms MultiPandora.bellmanO1_le_bellmanV
#print axioms MultiPandora.one_order_upper_family
#print axioms MultiPandora.committing_upper_family
