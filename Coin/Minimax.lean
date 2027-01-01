module

public import Coin.Ballots
public import Mathlib.Topology.Sion

/-!
# Minimax for finite games, and matchings with real weights
-/

@[expose] public section

open MeasureTheory

namespace MetricVoting

/-- The probability distributions on a finite set, as functions. -/
def Mixed (A : Type*) [Fintype A] : Set (A → ℝ) := {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

variable {A B : Type*} [Fintype A] [Fintype B]

theorem mixed_nonempty [Nonempty A] : (Mixed A).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary A) 1, fun a ↦ by
    by_cases h : a = Classical.arbitrary A <;> simp [h], by simp⟩

theorem convex_mixed : Convex ℝ (Mixed A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

theorem isCompact_mixed : IsCompact (Mixed A) := by
  refine (isCompact_univ_pi fun _ : A ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun x hx a _ ↦ ⟨hx.1 a, ?_⟩
  · convert (isClosed_iInter fun a : A ↦ isClosed_le
      (continuous_const (y := (0 : ℝ))) (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)
        (continuous_const (y := (1 : ℝ))))
    ext
    simp [Mixed]
  · exact hx.2 ▸ Finset.single_le_sum (fun a _ ↦ hx.1 a) (Finset.mem_univ a)

/-- In a finite game with payoff matrix M, if every mixed strategy y of the opponent has a reply
that pays at least c, then some mixed strategy x pays at least c against every column. -/
theorem minimax [Nonempty A] [Nonempty B] (M : A → B → ℝ) (c : ℝ)
    (h : ∀ y ∈ Mixed B, ∃ a, c ≤ ∑ b, y b * M a b) :
    ∃ x ∈ Mixed A, ∀ b, c ≤ ∑ a, x a * M a b := by
  classical
  let f (x : A → ℝ) (y : B → ℝ) : ℝ := -∑ a, ∑ b, x a * y b * M a b
  have hx (y : B → ℝ) : IsLinearMap ℝ fun x ↦ f x y :=
    ⟨fun x x' ↦ by simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring,
      fun t x ↦ by simp only [f, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring⟩
  have hy (x : A → ℝ) : IsLinearMap ℝ (f x) :=
    ⟨fun y y' ↦ by simp only [f, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring,
      fun t y ↦ by
        simp only [f, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring⟩
  obtain ⟨x, hxA, y, hyB, hxy⟩ := Sion.exists_isSaddlePointOn (f := f) (mixed_nonempty (A := A))
    convex_mixed isCompact_mixed
    (fun y _ ↦ (by fun_prop : Continuous fun x ↦ f x y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ ((hx y).mk' _ |>.convexOn convex_mixed).quasiconvexOn)
    convex_mixed (mixed_nonempty (A := B)) isCompact_mixed
    (fun x _ ↦ (by fun_prop : Continuous (f x)).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ ↦ ((hy x).mk' _ |>.concaveOn convex_mixed).quasiconcaveOn)
  refine ⟨x, hxA, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := h y hyB
  have hsA : (Pi.single a 1 : A → ℝ) ∈ Mixed A :=
    ⟨fun i ↦ by by_cases h : i = a <;> simp [h], by simp⟩
  have hsB : (Pi.single b 1 : B → ℝ) ∈ Mixed B :=
    ⟨fun i ↦ by by_cases h : i = b <;> simp [h], by simp⟩
  have := hxy _ hsA _ hsB
  simp only [f, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_le_neg_iff] at this
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at this
  exact ha.trans this

end MetricVoting
