module

public import Coin.Transition

/-!
# Descent

We repeat the transition until the error bound is small. The number of steps isn't bounded by a
constant. We start at a candidate that minimizes a combination of the error bound and of the
distance to the first candidate. Then every step is small, and each new candidate is above all
earlier ones for almost all voters.
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype V] [Fintype C] {E : Ballots C V} {ε δ : ℝ} {e : C}

/-- The least error bound of a candidate. -/
theorem exists_least_bound {D : ℝ} {f : C} (hf : HasBound E D f) :
    ∃ D', HasBound E D' f ∧ ∀ D, HasBound E D f → D' ≤ D := by
  classical
  let F (K : Finset C) : ℝ :=
    if 7 / 8 ≤ E.q K then E.q K - 1 / 2048 * (1 - E.q K) - E.p f K else 0
  obtain ⟨K, -, hK⟩ := Finset.univ.exists_max_image F ⟨∅, Finset.mem_univ _⟩
  have h0 : 0 ≤ F K := by
    refine le_trans (le_of_eq ?_) (hK ∅ (Finset.mem_univ _))
    have : E.q ∅ = 0 := by simp [Ballots.q, wt]
    simp only [F, this]
    norm_num
  refine ⟨F K, ⟨h0, hf.small, fun S hS ↦ ?_⟩, fun D hD ↦ ?_⟩
  · have := hK S (Finset.mem_univ _)
    simp only [F, ite_eq_left hS] at this ⊢
    linarith
  · simp only [F]
    split_ifs with h
    · linarith [hD.large K h]
    · exact hD.nonneg

/-- The steps after the first one. Here Z contains the candidates seen so far. -/
theorem descent_run (hE : Bad E ε) (he : Strong E δ e) (hε : 0 < ε) (hεδ : ε ≤ δ) {r Dz N : ℝ}
    {z p : C} (hr : 2 ^ 65 * δ ≤ r) (hz : E.rho z e + 2 ^ 30 * Dz + 2 * r ≤ 1 / 2 ^ 32)
    (hmin : ∀ f D, HasBound E D f → Dz ≤ D + E.rho f z / 2 ^ 30)
    (hp : E.rho p e ≤ N) (hN : N ≤ Dz + 20 * δ + 2 ^ 29 * (20 * δ)) (n : ℕ) :
    ∀ (Z : Finset C) (f : C) (D Δ : ℝ), Fintype.card C - Z.card = n → z ∈ Z → p ∈ Z →
      HasBound E D f → (∀ y ∈ Z, E.rho f y ≤ 2 ^ 28 * Δ) → Δ ≤ 2 ^ 36 * δ →
      D ≤ N + 2 ^ 30 * (20 * δ) + 20 * δ →
      (2 * (20 * δ) < Δ → D ≤ N + 2 ^ 30 * (20 * δ)) →
      ∃ g D', HasBound E D' g ∧ D' ≤ r ∧ E.rho g z ≤ 2 ^ 64 * δ := by
  classical
  have hδ : 0 < δ := hε.trans_le hεδ
  have hz0 := E.rho_nonneg z e
  norm_num at hr hz hN
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z f D Δ hn hzZ hpZ hf hZ hΔ hD hD'
    by_cases hDr : D ≤ r
    · exact ⟨f, D, hf, hDr, by linarith [hZ z hzZ]⟩
    rw [not_le] at hDr
    have hfz := hZ z hzZ
    have hfe : E.rho f e ≤ 1 / 2 ^ 32 := by
      have := E.rho_triangle f e z
      norm_num at hfz hΔ ⊢
      linarith
    norm_num at hD hD' hΔ hZ hfz
    obtain ⟨f', D₁, Δ₁, hf', hΔ₁, hδΔ, h1, h2, h3, h4⟩ :=
      transition hE he hε hεδ hf (by norm_num; linarith) (by norm_num; linarith) hfe
    norm_num at h1 h2 h3 h4
    have hΔ₁' : Δ₁ ≤ 68719476736 * δ := by
      have h5 := hmin f' D₁ hf'
      have h6 := E.rho_triangle f' z f
      norm_num at h5
      linarith
    have h5 (y : C) (hy : y ∈ Z) : wt E.mass (fun v ↦ ¬ E.rank v f' < E.rank v y) ≤
        268435456 * Δ₁ := by
      simpa only [not_lt] using h4 y (by linarith [hZ y hy])
    have hnot : f' ∉ Z := fun h ↦ by
      have h6 := h5 f' h
      rw [E.wt_not] at h6
      simp only [lt_irrefl] at h6
      have : wt E.mass (fun _ ↦ False) = 0 := by simp [wt]
      linarith
    have hcard : (insert f' Z).card = Z.card + 1 := Finset.card_insert_of_notMem hnot
    have hle : (insert f' Z).card ≤ Fintype.card C := Finset.card_le_univ _
    have hDN : Δ₁ ≤ 2 * (20 * δ) → D ≤ N + 2 ^ 30 * (20 * δ) := fun hl ↦ by
      norm_num
      rcases le_or_gt Δ (2 * (20 * δ)) with h | h
      · have h6 := E.rho_triangle f e p
        have h7 := hZ p hpZ
        linarith
      · linarith [hD' (by linarith)]
    norm_num at hDN
    refine ih (Fintype.card C - (insert f' Z).card) (by omega) (insert f' Z) f' D₁ Δ₁ rfl
      (Finset.mem_insert_of_mem hzZ) (Finset.mem_insert_of_mem hpZ) hf' (fun y hy ↦ ?_)
      (by norm_num; linarith) ?_ fun h ↦ ?_
    · norm_num
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [E.rho_self]; linarith
      · exact (wt_mono E.nonneg fun v hv ↦ not_lt.2 (le_of_lt hv)).trans (h5 y hy)
    · norm_num
      rcases le_or_gt Δ₁ (40 * δ) with h | h
      · linarith [hDN (by linarith)]
      · linarith
    · norm_num
      linarith

theorem descent (hE : Bad E ε) (he : Strong E δ e) (hε : 0 < ε) (hεδ : ε ≤ δ) {r D₀ : ℝ} {f₀ : C}
    (hr : 2 ^ 65 * δ ≤ r) (hf₀ : HasBound E D₀ f₀)
    (h₀ : E.rho f₀ e + 2 ^ 31 * (D₀ + r) ≤ 1 / 2 ^ 32) :
    ∃ f D, HasBound E D f ∧ D ≤ 2 * r ∧ E.rho f e ≤ 2 ^ 29 * r ∧
      E.rho f f₀ ≤ 2 ^ 30 * (D₀ + r) := by
  classical
  have hδ : 0 < δ := hε.trans_le hεδ
  have hD₀ := hf₀.nonneg
  -- the first candidate of the descent
  have hb (f : {f : C // ∃ D, HasBound E D f}) := exists_least_bound f.2.choose_spec
  choose bnd hbnd hleast using hb
  obtain ⟨⟨z, hz'⟩, -, hzmin⟩ := Finset.univ.exists_min_image
    (fun f : {f : C // ∃ D, HasBound E D f} ↦ bnd f + E.rho f f₀ / 2 ^ 30)
    ⟨⟨f₀, D₀, hf₀⟩, Finset.mem_univ _⟩
  have hzD := hbnd ⟨z, hz'⟩
  generalize hDz : bnd ⟨z, hz'⟩ = Dz at hzD hzmin
  have hzmin' (f : C) (D : ℝ) (hf : HasBound E D f) :
      Dz + E.rho z f₀ / 2 ^ 30 ≤ D + E.rho f f₀ / 2 ^ 30 := by
    have h1 := hzmin ⟨f, D, hf⟩ (Finset.mem_univ _)
    have h2 := hleast ⟨f, D, hf⟩ D hf
    linarith
  have hDz0 := hzD.nonneg
  have h1 := hzmin' f₀ D₀ hf₀
  have h2 := E.rho_nonneg z f₀
  have h3 := E.rho_triangle z e f₀
  have h4 := E.rho_nonneg z e
  have h5 := E.rho_nonneg f₀ e
  rw [E.rho_self] at h1
  have hmin (f : C) (D : ℝ) (hf : HasBound E D f) : Dz ≤ D + E.rho f z / 2 ^ 30 := by
    have h6 := hzmin' f D hf
    have h7 := E.rho_triangle f f₀ z
    norm_num at h6 ⊢
    linarith
  obtain ⟨g, D, hg, hDr, hgz⟩ : ∃ g D, HasBound E D g ∧ D ≤ r ∧ E.rho g z ≤ 2 ^ 64 * δ := by
    by_cases hDr : Dz ≤ r
    · exact ⟨z, Dz, hzD, hDr, by rw [E.rho_self]; positivity⟩
    norm_num at hr h₀ h1
    obtain ⟨p, D₁, Δ₁, hp, hΔ₁, hδΔ, h6, h7, -, -⟩ :=
      transition hE he hε hεδ hzD (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith)
    have h8 := hmin p D₁ hp
    norm_num at h6 h7 h8
    refine descent_run hE he hε hεδ (N := D₁ + 2 ^ 29 * (20 * δ)) (z := z) (p := p)
      (by norm_num; linarith) (by norm_num; linarith) hmin (by norm_num; linarith)
      (by norm_num; linarith) _ {z, p} p D₁ Δ₁ rfl (by simp) (by simp) hp (fun y hy ↦ ?_)
      (by norm_num; linarith) (by norm_num; linarith) fun _ ↦ by norm_num; linarith
    norm_num
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h6
    · rw [Finset.mem_singleton.1 hy, E.rho_self]; linarith
  -- one more transition
  have h6 := E.rho_triangle g e z
  have h7 := hg.nonneg
  norm_num at hr h₀ h1 hgz
  obtain ⟨f, D', Δ, hf, hΔ, hδΔ, h8, h9, -, -⟩ :=
    transition hE he hε hεδ hg (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith)
  have h10 := hf.nonneg
  have h11 := E.rho_triangle f f₀ g
  have h12 := E.rho_triangle g f₀ z
  norm_num at h8 h9 ⊢
  exact ⟨f, D', hf, by linarith, by linarith, by linarith⟩

end MetricVoting
