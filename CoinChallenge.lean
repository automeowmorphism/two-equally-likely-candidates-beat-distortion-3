module

public import Mathlib

/-!
# Two candidates and a fair coin

Can we always choose two candidates, looking only at the rankings, so that a fair coin between them
has metric distortion below 3 by a fixed amount? Cai, Gao, Ramakrishnan and Wang conjecture that
this is possible, in "Distortion of Metric Voting with Bounded Randomness", arXiv 2602.08871.

An election has finitely many candidates and voters, and each voter ranks the candidates strictly.
Candidates and voters are points of one pseudometric space, which we don't see. A voter is at least
as close to a candidate as to every candidate ranked lower, and equal distances are allowed.
-/

@[expose] public section

universe u v

namespace MetricVoting

/-- The mean distance from candidate `i` to the voters. -/
noncomputable def socialCost {C : Type u} {V : Type v} [Fintype V]
    (d : PseudoMetricSpace (V ⊕ C)) (i : C) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, d.dist (.inr i) (.inl v)

/-- Choosing `a` or `b` with probability 1/2 each has distortion at most `α`: for every metric
that is consistent with the rankings, the expected social cost is at most `α` times the social
cost of any candidate. Here `(profile v).lt i j` means that voter `v` prefers `i` to `j`. -/
def FairPairHasDistortionAtMost {C : Type u} {V : Type v} [Fintype V]
    (profile : V → LinearOrder C) (a b : C) (α : ℝ) : Prop :=
  ∀ d : PseudoMetricSpace (V ⊕ C),
    (∀ (v : V) (i j : C), (profile v).lt i j →
      d.dist (.inr i) (.inl v) ≤ d.dist (.inr j) (.inl v)) →
    ∀ c : C, 1 / 2 * socialCost d a + 1 / 2 * socialCost d b ≤ α * socialCost d c

/-- Every election has two candidates, possibly equal, such that a fair coin between them has
distortion below 3 by a fixed amount. -/
theorem exists_fairPair_distortion_lt_three :
    ∃ ε > (0 : ℝ),
      ∀ (C : Type u) [Fintype C] [Nonempty C]
        (V : Type v) [Fintype V] [Nonempty V] (profile : V → LinearOrder C),
        ∃ a b : C, FairPairHasDistortionAtMost profile a b (3 - ε) := by
  sorry

/-- The bound 3 cannot be lowered to a number below 8/3: for every `ε > 0` there is an election in
which no fair pair has distortion at most `8/3 - ε`. -/
theorem exists_election_no_fairPair_distortion_le :
    ∀ ε > (0 : ℝ),
      ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
        (V : Type) (_ : Fintype V) (_ : Nonempty V) (profile : V → LinearOrder C),
        ∀ a b : C, ¬ FairPairHasDistortionAtMost profile a b (8 / 3 - ε) := by
  sorry

end MetricVoting
