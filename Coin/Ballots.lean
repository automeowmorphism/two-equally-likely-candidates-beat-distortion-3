module

public import Coin.Defs

/-!
# Weighted ballots

For the proof we write a ranking as an injective position function (smaller is better), and allow
weights on the voters.
-/

@[expose] public section

namespace MetricVoting

/-- The total weight of the voters with property A. -/
noncomputable def wt {V : Type*} [Fintype V] (ω : V → ℝ) (A : V → Prop) : ℝ :=
  open scoped Classical in ∑ v, if A v then ω v else 0

section Weights

variable {V : Type*} [Fintype V] {ω ω' : V → ℝ} {A B D : V → Prop}

theorem wt_nonneg (hω : ∀ v, 0 ≤ ω v) (A : V → Prop) : 0 ≤ wt ω A :=
  Finset.sum_nonneg fun v _ ↦ by split_ifs <;> simp [hω]

theorem wt_mono (hω : ∀ v, 0 ≤ ω v) (h : ∀ v, A v → B v) : wt ω A ≤ wt ω B :=
  Finset.sum_le_sum fun v _ ↦ by
    have := h v; have := hω v
    split_ifs <;> simp_all

theorem wt_le_add (hω : ∀ v, 0 ≤ ω v) (h : ∀ v, A v → B v ∨ D v) :
    wt ω A ≤ wt ω B + wt ω D := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have := h v; have := hω v
  split_ifs <;> first | tauto | linarith

theorem add_wt_le (hω : ∀ v, 0 ≤ ω v) (hB : ∀ v, B v → A v) (hD : ∀ v, D v → A v)
    (h : ∀ v, B v → ¬ D v) : wt ω B + wt ω D ≤ wt ω A := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have := h v; have := hB v; have := hD v; have := hω v
  split_ifs <;> first | tauto | linarith

theorem wt_add (A : V → Prop) : wt (fun v ↦ ω v + ω' v) A = wt ω A + wt ω' A := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

theorem wt_mul (c : ℝ) (A : V → Prop) : wt (fun v ↦ c * ω v) A = c * wt ω A := by
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

theorem wt_true : wt ω (fun _ ↦ True) = ∑ v, ω v := by simp [wt]

theorem wt_le_wt (h : ∀ v, A v → ω v ≤ ω' v) : wt ω A ≤ wt ω' A :=
  Finset.sum_le_sum fun v _ ↦ by
    have := h v
    split_ifs <;> simp_all

theorem wt_congr (h : ∀ v, A v ↔ B v) : wt ω A = wt ω B := by
  rw [show A = B from funext fun v ↦ propext (h v)]

end Weights

/-- Weighted ballots: `rank v i < rank v j` means that voter v prefers i to j. -/
structure Ballots (C V : Type*) [Fintype V] where
  rank : V → C → ℕ
  inj : ∀ v, Function.Injective (rank v)
  mass : V → ℝ
  nonneg : ∀ v, 0 ≤ mass v
  total : ∑ v, mass v = 1
  top : V → C
  top_le : ∀ v c, rank v (top v) ≤ rank v c

namespace Ballots

variable {C V : Type*} [Fintype V] (E : Ballots C V)

/-- Voter v ranks c at least as high as some member of S. -/
def Reach (c : C) (S : Finset C) (v : V) : Prop := ∃ j ∈ S, E.rank v c ≤ E.rank v j

/-- The share of voters who rank c at least as high as some member of S. -/
noncomputable def p (c : C) (S : Finset C) : ℝ := wt E.mass (E.Reach c S)

/-- The share of voters whose first choice is in S. -/
noncomputable def q (S : Finset C) : ℝ := wt E.mass fun v ↦ E.top v ∈ S

/-- The share of voters who prefer i to c. -/
noncomputable def rho (c i : C) : ℝ := wt E.mass fun v ↦ E.rank v i < E.rank v c

theorem p_nonneg (c : C) (S : Finset C) : 0 ≤ E.p c S := wt_nonneg E.nonneg _

theorem q_nonneg (S : Finset C) : 0 ≤ E.q S := wt_nonneg E.nonneg _

theorem rho_nonneg (c i : C) : 0 ≤ E.rho c i := wt_nonneg E.nonneg _

theorem wt_le_one (A : V → Prop) : wt E.mass A ≤ 1 := by
  rw [← E.total, ← wt_true]
  exact wt_mono E.nonneg fun _ _ ↦ trivial

theorem one_le_add {A B : V → Prop} (h : ∀ v, A v ∨ B v) : 1 ≤ wt E.mass A + wt E.mass B := by
  rw [← E.total, ← wt_true]
  exact wt_le_add E.nonneg fun v _ ↦ h v

theorem p_le_one (c : C) (S : Finset C) : E.p c S ≤ 1 := E.wt_le_one _

theorem q_le_one (S : Finset C) : E.q S ≤ 1 := E.wt_le_one _

theorem rho_self (c : C) : E.rho c c = 0 := by simp [rho, wt]

theorem rho_triangle (c i j : C) : E.rho c i ≤ E.rho c j + E.rho j i :=
  wt_le_add E.nonneg fun v h ↦ by omega

theorem p_of_mem {c : C} {S : Finset C} (h : c ∈ S) : E.p c S = 1 := by
  rw [← E.total, ← wt_true]
  exact wt_congr fun v ↦ iff_of_true ⟨c, h, le_rfl⟩ trivial

theorem p_mono (c : C) {S T : Finset C} (h : S ⊆ T) : E.p c S ≤ E.p c T :=
  wt_mono E.nonneg fun _ ⟨j, hj, hv⟩ ↦ ⟨j, h hj, hv⟩

theorem q_mono {S T : Finset C} (h : S ⊆ T) : E.q S ≤ E.q T := wt_mono E.nonneg fun _ hv ↦ h hv

/-- If c is rarely below e, then c reaches nearly as much as e. -/
theorem p_ge (c e : C) (S : Finset C) : E.p e S - E.rho c e ≤ E.p c S := by
  have : E.p e S ≤ E.p c S + E.rho c e := wt_le_add E.nonneg fun v ⟨j, hj, hv⟩ ↦ by
    by_cases h : E.rank v e < E.rank v c
    · exact .inr h
    · exact .inl ⟨j, hj, by omega⟩
  linarith

variable [DecidableEq C]

/-- The share of first places of one candidate. -/
noncomputable def score (j : C) : ℝ := E.q {j}

omit [DecidableEq C] in
theorem score_nonneg (j : C) : 0 ≤ E.score j := E.q_nonneg _

theorem q_eq_sum (S : Finset C) : E.q S = ∑ j ∈ S, E.score j := by
  classical
  simp only [score, q, wt, Finset.mem_singleton]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

theorem q_union {S T : Finset C} (h : Disjoint S T) : E.q (S ∪ T) = E.q S + E.q T := by
  simp only [q_eq_sum, Finset.sum_union h]

omit [DecidableEq C] in
theorem q_univ [Fintype C] : E.q Finset.univ = 1 := by
  rw [← E.total, ← wt_true]
  exact wt_congr fun v ↦ by simp

end Ballots

end MetricVoting
