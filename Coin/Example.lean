module

public import Coin.Defs

/-!
# Elections in which every fair pair is bad

Three blocks of candidates in a cycle, and a cycle inside every block.
-/

@[expose] public section

namespace MetricVoting

section Certificate

variable {C V : Type} [DecidableEq C] [DecidableEq V]

/-- Candidates have distance 2, except inside S, where they have distance 0. Voter `v` has
distance `h v` to a candidate, or `h v + 2` if all of S is ranked above it. -/
@[reducible] def starMetric (S : Finset C) (h : V → ℝ) (b : V → C → Prop)
    [∀ v i, Decidable (b v i)] (hh : ∀ v, h v = 0 ∨ h v = 1) (hS : ∀ v, ∀ i ∈ S, ¬ b v i)
    (h0 : ∀ v, h v = 0 → ∀ i, i ∉ S → b v i) : PseudoMetricSpace (V ⊕ C) where
  dist
    | .inl v, .inl w => if v = w then 0 else h v + h w
    | .inl v, .inr i => h v + if b v i then 2 else 0
    | .inr i, .inl v => h v + if b v i then 2 else 0
    | .inr i, .inr j => if i = j ∨ i ∈ S ∧ j ∈ S then 0 else 2
  dist_self x := by cases x <;> simp
  dist_comm x y := by
    rcases x with v | i <;> rcases y with w | j <;> simp only [eq_comm, and_comm, add_comm]
  dist_triangle x y z := by
    rcases x with v | i <;> rcases y with w | j <;> rcases z with u | l <;> dsimp only
    · have := hh v; have := hh w; have := hh u
      split_ifs <;> grind
    · have := hh v; have := hh w; have := hS v l; have := h0 w; have := h0 v
      split_ifs <;> grind
    · have := hh v; have := hh u; have := hS v j; have := hS u j; have := fun h ↦ h0 v h j; have := fun h ↦ h0 u h j
      split_ifs <;> grind
    · have := hh v; have := hS v; have := h0 v
      split_ifs <;> grind
    · have := hh w; have := hh u; have := hS w i; have := h0 w; have := h0 u
      split_ifs <;> grind
    · have := hh w; have := hS w; have := h0 w
      split_ifs <;> grind
    · have := hh u; have := hS u; have := h0 u
      split_ifs <;> grind
    · split_ifs <;> grind

/-- If S is above a candidate for many voters, but on top for few, then this candidate is far
from optimal. All numbers count voters. -/
theorem FairPairHasDistortionAtMost.count_le [Fintype V] [Nonempty V] {profile : V → LinearOrder C}
    {a b : C} {α : ℝ} (hab : FairPairHasDistortionAtMost profile a b α) (S : Finset C) {c : C}
    (hc : c ∈ S) (A B T : Finset V) (hA : ∀ v ∈ A, ∀ j ∈ S, (profile v).lt j a)
    (hB : ∀ v ∈ B, ∀ j ∈ S, (profile v).lt j b)
    (hT : ∀ v ∈ T, ∀ i ∉ S, ∀ j ∈ S, (profile v).lt j i) (hα : 1 ≤ α) :
    (A.card : ℝ) + B.card ≤ (α - 1) * (Fintype.card V - T.card) := by
  classical
  let h (v : V) : ℝ := if ∀ i ∉ S, ∀ j ∈ S, (profile v).lt j i then 0 else 1
  let d := starMetric S h (fun v i ↦ ∀ j ∈ S, (profile v).lt j i)
    (fun v ↦ by unfold h; split_ifs <;> simp)
    (fun v i hi hb ↦ @lt_irrefl _ (profile v).toPreorder i (hb i hi))
    (fun v hv i hi ↦ by
      by_contra hn
      have : h v = 1 := ite_eq_right fun hall ↦ hn (hall i hi)
      rw [hv] at this; exact zero_ne_one this)
  have key := hab d (fun v i j hij ↦ by
    change h v + (if _ then _ else _) ≤ h v + (if _ then _ else _)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (fun l hl ↦ @lt_trans _ (profile v).toPreorder _ _ _ (h1 l hl) hij) h2
    · linarith
    · exact le_rfl) c
  have cost (i : C) (I : Finset V) (hI : ∀ v ∈ I, ∀ j ∈ S, (profile v).lt j i) :
      (1 / (Fintype.card V : ℝ)) * (∑ v, h v + 2 * I.card) ≤ socialCost d i := by
    unfold socialCost
    gcongr
    change _ ≤ ∑ v, (h v + if ∀ j ∈ S, (profile v).lt j i then 2 else 0)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ)]
    gcongr
    intro v hv
    simpa using hI v hv
  have costc : socialCost d c = (1 / (Fintype.card V : ℝ)) * ∑ v, h v := by
    unfold socialCost
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change h v + (if _ then _ else _) = h v
    rw [ite_eq_right fun hb ↦ @lt_irrefl _ (profile v).toPreorder c (hb c hc), add_zero]
  have hsum : ∑ v, h v ≤ Fintype.card V - T.card := by
    have : ∑ v, h v ≤ ∑ v, (1 - if v ∈ T then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hv : v ∈ T
      · have : h v = 0 := ite_eq_left (hT v hv)
        simp [this, hv]
      · simp only [hv, ite_false, sub_zero]
        unfold h; split_ifs <;> norm_num
    simpa using this
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := cost a A hA
  have h2 := cost b B hB
  rw [costc] at key
  have : (1 / (Fintype.card V : ℝ)) * (∑ v, h v + A.card + B.card) ≤
      (1 / (Fintype.card V : ℝ)) * (α * ∑ v, h v) := by linarith
  have := le_of_mul_le_mul_left this (by positivity)
  nlinarith

end Certificate

/-- Voter (s, t) ranks the blocks in cyclic order from s, and every block in cyclic order
from t. -/
@[reducible] noncomputable def cyclicProfile (n : ℕ) (v : Fin 3 × Fin (n + 1)) :
    LinearOrder (Fin 3 × Fin (n + 1)) :=
  LinearOrder.lift' (fun c ↦ toLex (c.1 - v.1, c.2 - v.2)) fun c c' h ↦ by
    simpa [Prod.ext_iff] using h

variable {n : ℕ}

theorem cyclicProfile_lt {v c c' : Fin 3 × Fin (n + 1)} : (cyclicProfile n v).lt c c' ↔
    c.1 - v.1 < c'.1 - v.1 ∨ c.1 = c'.1 ∧ c.2 - v.2 < c'.2 - v.2 := by
  change toLex (c.1 - v.1, c.2 - v.2) < toLex (c'.1 - v.1, c'.2 - v.2) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp

theorem FairPairHasDistortionAtMost.symm {C V : Type} [Fintype V] {profile : V → LinearOrder C}
    {a b : C} {α : ℝ} (h : FairPairHasDistortionAtMost profile a b α) :
    FairPairHasDistortionAtMost profile b a α := fun d hd c ↦ by linarith [h d hd c]

/-- Two candidates in the same block: the block before theirs is far better. -/
theorem same_block {a b : Fin 3 × Fin (n + 1)} {α : ℝ} (hα : 1 ≤ α) (hab : a.1 = b.1)
    (h : FairPairHasDistortionAtMost (cyclicProfile n) a b α) : 3 ≤ α := by
  have hlt : ∀ x y z : Fin 3, z ≠ x → y = x - 1 → y - z < x - z := by decide
  have hle : ∀ x y : Fin 3, y ≠ x → x - x < y - x := by decide
  have := h.count_le (Finset.univ.filter fun c ↦ c.1 = a.1 - 1) (c := (a.1 - 1, 0)) (by simp)
    ({a.1}ᶜ ×ˢ Finset.univ) ({a.1}ᶜ ×ˢ Finset.univ) ({a.1 - 1} ×ˢ Finset.univ)
    (fun v hv j hj ↦ cyclicProfile_lt.2 (.inl (hlt _ _ _ (by simpa using hv) (by simpa using hj))))
    (fun v hv j hj ↦ cyclicProfile_lt.2 (.inl (hlt _ _ _ (by simpa [← hab] using hv)
      (by simpa [← hab] using hj))))
    (fun v hv i hi j hj ↦ cyclicProfile_lt.2 (.inl (by
      have h1 : v.1 = a.1 - 1 := by simpa [eq_comm, Prod.ext_iff] using hv
      have h2 : j.1 = a.1 - 1 := by simpa using hj
      rw [h1, h2]
      exact hle _ _ (by simpa using hi)))) hα
  simp [Finset.card_compl] at this
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The block of b follows the block of a: the candidate before a is far better. -/
theorem next_block {a b : Fin 3 × Fin (n + 1)} {α : ℝ} (hα : 1 ≤ α) (hab : b.1 = a.1 + 1)
    (h : FairPairHasDistortionAtMost (cyclicProfile n) a b α) :
    5 * (n : ℝ) + 2 ≤ (α - 1) * (3 * n + 2) := by
  have hlt : ∀ x z : Fin 3, z ≠ x + 1 → x - z < x + 1 - z := by decide
  have := h.count_le {(a.1, a.2 - 1)} (c := (a.1, a.2 - 1)) (by simp)
    (Finset.univ ×ˢ {a.2}ᶜ) ({a.1 + 1}ᶜ ×ˢ Finset.univ) {(a.1, a.2 - 1)}
    (fun v hv j hj ↦ cyclicProfile_lt.2 (.inr (by
      rw [Finset.mem_singleton] at hj
      subst hj
      refine ⟨rfl, ?_⟩
      have : v.2 ≠ a.2 := by simpa using hv
      change a.2 - 1 - v.2 < a.2 - v.2
      rw [sub_right_comm, Fin.sub_one_lt_iff, Fin.pos_iff_ne_zero, sub_ne_zero]
      exact this.symm)))
    (fun v hv j hj ↦ cyclicProfile_lt.2 (.inl (by
      rw [Finset.mem_singleton] at hj
      subst hj
      rw [hab]
      exact hlt _ _ (by simpa using hv))))
    (fun v hv i hi j hj ↦ cyclicProfile_lt.2 (by
      rw [Finset.mem_singleton] at hj hv hi
      subst hj hv
      simp only [sub_self, Fin.pos_iff_ne_zero, sub_ne_zero]
      by_contra hc
      push Not at hc
      exact hi (Prod.ext hc.1 (hc.2 hc.1.symm)))) hα
  simp [Finset.card_compl] at this
  linarith

/-- The bound 3 cannot be lowered to a number below 8/3: for every `ε > 0` there is an election in
which no fair pair has distortion at most `8/3 - ε`. -/
theorem exists_election_no_fairPair_distortion_le :
    ∀ ε > (0 : ℝ),
      ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
        (V : Type) (_ : Fintype V) (_ : Nonempty V) (profile : V → LinearOrder C),
        ∀ a b : C, ¬ FairPairHasDistortionAtMost profile a b (8 / 3 - ε) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  rw [div_lt_iff₀ hε] at hn
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, cyclicProfile n,
    fun a b h ↦ ?_⟩
  have h' : FairPairHasDistortionAtMost (cyclicProfile n) a b (8 / 3 - min ε 1) :=
    fun d hd c ↦ (h d hd c).trans (by
      have : 0 ≤ socialCost d c := by unfold socialCost; positivity
      gcongr
      exact min_le_left _ _)
  have h1 : (1 : ℝ) ≤ 8 / 3 - min ε 1 := by linarith [min_le_right ε 1]
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have hm : 2 / 3 < min ε 1 * (n + 2 / 3) := by
    rcases min_cases ε 1 with hc | hc <;> rw [hc.1]
    · nlinarith
    · have : (1 : ℝ) ≤ n := by
        have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) (lt_of_lt_of_eq hn rfl) |> fun _ ↦ by
          by_contra h
          nlinarith
        exact_mod_cast this
      linarith
  have key : ∀ x y : Fin 3, x = y ∨ y = x + 1 ∨ x = y + 1 := by decide
  rcases key a.1 b.1 with hc | hc | hc
  · linarith [same_block h1 hc h']
  · nlinarith [next_block h1 hc h']
  · nlinarith [next_block h1 hc h'.symm]

end MetricVoting
