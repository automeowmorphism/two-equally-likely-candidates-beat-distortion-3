module

public import Coin.Descent
public import Coin.Undominated

/-!
# The main theorem

The candidates that are close to e and have a small error bound form a nonempty set. Among them we
take a pair that none of them beats too often. The pair has a common superior, and the descent leads
from there back into the set, which is a contradiction.
-/

@[expose] public section

universe u v

namespace MetricVoting

section Contradiction

variable {C V : Type*} [Fintype V] [Fintype C] {E : Ballots C V} {ε δ : ℝ} {e : C}

/-- The election with the candidates of a nonempty set T. -/
noncomputable def Ballots.restrict (E : Ballots C V) (T : Set C) [Nonempty T] : Ballots T V where
  rank v i := E.rank v i
  inj v _ _ h := Subtype.ext (E.inj v h)
  mass := E.mass
  nonneg := E.nonneg
  total := E.total
  top v := (Finite.exists_min fun i : T ↦ E.rank v i).choose
  top_le v := (Finite.exists_min fun i : T ↦ E.rank v i).choose_spec

/-- Near a candidate o that is rarely below e there is a candidate with a small error bound. -/
theorem exists_near (he : Strong E δ e) (hδ : 0 ≤ δ) {o : C} (ho : o ≠ e) {β : ℝ}
    (hβ : E.rho o e + δ ≤ β) (hβ' : β ≤ 1 / 65536) :
    ∃ f, HasBound E (2 * β) f ∧ E.rho f o ≤ 2 ^ 24 * β := by
  classical
  have h1 : E.p e {o} = E.rho o e := wt_congr fun v ↦ by
    simp only [Ballots.Reach, Finset.mem_singleton, exists_eq_left]
    exact ⟨fun h ↦ lt_of_le_of_ne h fun h' ↦ ho (E.inj v h').symm, le_of_lt⟩
  obtain ⟨J, f, hf, hJ, hr⟩ := repair he hδ (S := {o}) (by simp) (by linarith)
  have h2 := E.q_nonneg J
  have h3 := E.q_nonneg {o}
  have h4 := E.rho_nonneg o e
  refine ⟨f, hf.mono (by linarith), le_trans ?_ (hr.trans (by norm_num; linarith))⟩
  exact wt_mono E.nonneg fun v hv ↦ by simpa [Ballots.Reach] using hv

theorem not_bad [Nonempty C] (E : Ballots C V) : ¬ Bad E (1 / 2 ^ 186) := by
  classical
  intro hE
  obtain ⟨e, he⟩ := exists_strong hE (by positivity)
  have hδ : (4096 : ℝ) * (1 / 2 ^ 186) = 1 / 2 ^ 174 := by norm_num
  rw [hδ] at he
  let T : Set C := {f | E.rho f e ≤ 1 / 2 ^ 80 ∧ HasBound E (1 / 2 ^ 80) f}
  have hcompl {o a : C} {x : ℝ} (h : wt E.mass (fun v ↦ ¬ E.rank v o < E.rank v a) ≤ x) :
      E.rho o a ≤ x :=
    (wt_mono E.nonneg fun v hv ↦ not_lt.2 (le_of_lt hv)).trans h
  -- the set T is not empty
  obtain ⟨g, hg⟩ : ∃ g, g ∈ T := by
    obtain ⟨o, ho⟩ := exists_superior hE (by positivity) (by positivity) (by norm_num) he he
    simp only [and_self] at ho
    have hne : o ≠ e := fun h ↦ by
      subst h
      rw [E.wt_not] at ho
      have : wt E.mass (fun v ↦ E.rank v o < E.rank v o) = 0 := by simp [wt]
      rw [this] at ho
      norm_num at ho
    have h1 := hcompl ho
    obtain ⟨g, hg, hgo⟩ := exists_near he (by positivity) hne (β := 1 / 2 ^ 159)
      (by norm_num at h1 ⊢; linarith) (by norm_num)
    have h2 := E.rho_triangle g e o
    exact ⟨g, by norm_num at h1 h2 hgo ⊢; linarith, hg.mono (by norm_num)⟩
  have : Nonempty T := ⟨⟨g, hg⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := exists_undominated_pair (E.restrict T)
  -- a common superior of a and b
  have hs {c : C} (hc : c ∈ T) : Strong E (1 / 2 ^ 79) c := fun S ↦ by
    have h1 := he.of_rho (c := c) S
    have h2 := hc.1
    norm_num at h1 h2 ⊢
    linarith
  obtain ⟨o, ho⟩ := exists_superior hE (by positivity) (by positivity) (by norm_num) (hs ha) (hs hb)
  have hoe : E.rho o e + 1 / 2 ^ 174 ≤ 1 / 2 ^ 65 := by
    have h1 := hcompl ((wt_mono E.nonneg fun v hv h ↦ hv h.1).trans ho)
    have h2 := E.rho_triangle o e a
    have h3 := ha.1
    norm_num at h1 h2 h3 ⊢
    linarith
  obtain ⟨f₀, D₀, hf₀, hD₀, h₀⟩ : ∃ f₀ D₀, HasBound E D₀ f₀ ∧ D₀ ≤ 1 / 2 ^ 64 ∧
      E.rho f₀ o ≤ 1 / 2 ^ 40 := by
    by_cases h : o = e
    · subst h
      exact ⟨g, _, hg.2, by norm_num, hg.1.trans (by norm_num)⟩
    · obtain ⟨f, hf, hfo⟩ := exists_near he (by positivity) h (β := 1 / 2 ^ 65)
        hoe (by norm_num)
      exact ⟨f, _, hf, by norm_num, hfo.trans (by norm_num)⟩
  -- the descent back to T
  have h1 := E.rho_triangle f₀ e o
  obtain ⟨f, D, hf, hD, hfe, hff⟩ := descent hE he (by positivity) (by norm_num)
    (r := 1 / 2 ^ 109) (by norm_num) hf₀ (by norm_num at hD₀ h₀ hoe h1 ⊢; linarith)
  have hfT : f ∈ T := ⟨hfe.trans (by norm_num), hf.mono (hD.trans (by norm_num))⟩
  have h2 := hab ⟨f, hfT⟩
  have h3 := E.rho_triangle f o f₀
  have h4 : 1 ≤ wt E.mass (fun v ↦ E.rank v f < E.rank v a ∧ E.rank v f < E.rank v b) +
      (E.rho f o + wt E.mass fun v ↦ ¬ (E.rank v o < E.rank v a ∧ E.rank v o < E.rank v b)) := by
    refine (E.one_le_add (A := fun v ↦ E.rank v f < E.rank v a ∧ E.rank v f < E.rank v b)
      (B := fun v ↦ E.rank v o < E.rank v f ∨
        ¬ (E.rank v o < E.rank v a ∧ E.rank v o < E.rank v b)) fun v ↦ by omega).trans
      (add_le_add le_rfl (wt_le_add E.nonneg fun v hv ↦ hv))
  change wt E.mass (fun v ↦ E.rank v f < E.rank v a ∧ E.rank v f < E.rank v b) ≤ 5 / 6 at h2
  norm_num at hD₀ h₀ hff ho h2 h3 h4
  linarith

end Contradiction

section Metric

variable {C : Type u} {V : Type v} [Fintype C] [Fintype V]

/-- The number of candidates that voter v ranks above i. -/
noncomputable def position (profile : V → LinearOrder C) (v : V) (i : C) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun j ↦ (profile v).lt j i).card

omit [Fintype V] in
theorem position_lt {profile : V → LinearOrder C} {v : V} {i j : C} (h : (profile v).lt i j) :
    position profile v i < position profile v j := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.2 ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact @lt_trans _ (profile v).toPreorder _ _ _ hk h
  · simpa using h
  · simp

omit [Fintype V] in
theorem eq_or_lt_of_position_le {profile : V → LinearOrder C} {v : V} {i j : C}
    (h : position profile v i ≤ position profile v j) : i = j ∨ (profile v).lt i j := by
  rcases @lt_trichotomy _ (profile v) i j with h' | h' | h'
  · exact .inr h'
  · exact .inl h'
  · exact absurd (position_lt h') (not_lt.2 h)

variable [Nonempty C] [Nonempty V]

/-- The election as ballots, where all voters have the same weight. -/
noncomputable def toBallots (profile : V → LinearOrder C) : Ballots C V where
  rank := position profile
  inj v i j h := (eq_or_lt_of_position_le h.le).resolve_right fun h' ↦ (position_lt h').ne h
  mass _ := 1 / Fintype.card V
  nonneg _ := by positivity
  total := by simp
  top v := (Finite.exists_min (position profile v)).choose
  top_le v := (Finite.exists_min (position profile v)).choose_spec

/-- The certificate of a consistent metric and a candidate c, with any scale s that is at least the
social cost of c. -/
noncomputable def toCertificate {profile : V → LinearOrder C} (d : PseudoMetricSpace (V ⊕ C))
    (hd : ∀ (v : V) (i j : C), (profile v).lt i j →
      d.dist (.inr i) (.inl v) ≤ d.dist (.inr j) (.inl v)) (c : C) {s : ℝ} (hs : 0 < s)
    (hc : socialCost d c ≤ s) : Certificate (toBallots profile) where
  x i := d.dist (.inr i) (.inr c) / (2 * s)
  t v := d.dist (.inr c) (.inl v) / s
  o := c
  x_nonneg i := div_nonneg (@dist_nonneg _ d _ _) (by positivity)
  x_o := by rw [d.dist_self, zero_div]
  le v i j h := by
    have h1 : d.dist (.inr i) (.inl v) ≤ d.dist (.inr j) (.inl v) := by
      rcases eq_or_lt_of_position_le h with rfl | h
      · exact le_rfl
      · exact hd v i j h
    have h2 := d.dist_triangle (.inr i) (.inl v) (.inr c)
    have h3 := d.dist_triangle (.inr j) (.inr c) (.inl v)
    rw [d.dist_comm (.inl v)] at h2
    rw [div_add_div _ _ hs.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ s * (2 * s) := by positivity
    nlinarith
  total := by
    simp only [toBallots, mul_div_assoc']
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hs]
    exact hc

theorem socialCost_le {profile : V → LinearOrder C} (d : PseudoMetricSpace (V ⊕ C))
    (hd : ∀ (v : V) (i j : C), (profile v).lt i j →
      d.dist (.inr i) (.inl v) ≤ d.dist (.inr j) (.inl v)) (c : C) {s : ℝ} (hs : 0 < s)
    (hc : socialCost d c ≤ s) (a : C) :
    socialCost d a ≤ socialCost d c + 2 * s * (toCertificate d hd c hs hc).mean a := by
  have h (v : V) : d.dist (.inr a) (.inl v) ≤
      d.dist (.inr c) (.inl v) + 2 * s * (toCertificate d hd c hs hc).u a v := by
    obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter fun j ↦
      (toBallots profile).rank v a ≤ (toBallots profile).rank v j) ⟨a, by simp⟩
      (toCertificate d hd c hs hc).x
    have h1 : d.dist (.inr a) (.inl v) ≤ d.dist (.inr j) (.inl v) := by
      rcases eq_or_lt_of_position_le (Finset.mem_filter.1 hj).2 with rfl | h
      · exact le_rfl
      · exact hd v a j h
    have h2 := d.dist_triangle (.inr j) (.inr c) (.inl v)
    have h3 : 2 * s * (toCertificate d hd c hs hc).x j = d.dist (.inr j) (.inr c) :=
      mul_div_cancel₀ _ (by positivity)
    rw [Certificate.u, h, h3]
    linarith
  unfold socialCost Certificate.mean
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (h v) (show 0 ≤ 1 / (Fintype.card V : ℝ) by positivity)
  refine h1.trans (le_of_eq ?_)
  simp only [toBallots]
  ring

end Metric

/-- Every election has two candidates, possibly equal, such that a fair coin between them has
distortion below 3 by a fixed amount. -/
theorem exists_fairPair_distortion_lt_three :
    ∃ ε > (0 : ℝ),
      ∀ (C : Type u) [Fintype C] [Nonempty C]
        (V : Type v) [Fintype V] [Nonempty V] (profile : V → LinearOrder C),
        ∃ a b : C, FairPairHasDistortionAtMost profile a b (3 - ε) := by
  refine ⟨1 / 2 ^ 186, by positivity, fun C _ _ V _ _ profile ↦ ?_⟩
  have h := not_bad (toBallots profile)
  unfold Bad at h
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, fun d hd c ↦ ?_⟩
  by_contra! hlt
  have h0 : 0 ≤ socialCost d c := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun v _ ↦ @dist_nonneg _ d _ _)
  obtain ⟨g, hg⟩ : ∃ g, g = 1 / 2 * socialCost d a + 1 / 2 * socialCost d b -
    (3 - 1 / 2 ^ 186) * socialCost d c := ⟨_, rfl⟩
  have hs : 0 < socialCost d c + g / 4 := by linarith
  have hc : socialCost d c ≤ socialCost d c + g / 4 := by linarith
  have h1 := socialCost_le d hd c hs hc a
  have h2 := socialCost_le d hd c hs hc b
  have h3 := mul_le_mul_of_nonneg_left (hab (toCertificate d hd c hs hc)) hs.le
  norm_num at hg h3
  linarith

end MetricVoting
