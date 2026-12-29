/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
public import TauCeti.RingTheory.Poisson.Extension
public import TauCeti.RingTheory.Poisson.MvPolynomial
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Poisson brackets on the coordinate algebra of Laurent tuples

The coordinate algebra `lim_N k[q_(i,j) : j ≥ -N]` of the ind-affine space of `ι`-tuples of Laurent
series is a completion of the polynomial algebra `P = k[q_(i,j) : j ∈ ℤ]`. This file decides which
Poisson brackets on `P` extend to jointly continuous Poisson brackets on the completion. The
condition concerns the brackets of the variables only: in every stage `N`,

* `{q_p, q_q}` vanishes when both coordinates `p` and `q` have sufficiently high pole order, and
* for each fixed `p`, `{q_p, q_q}` vanishes when `q` has sufficiently high pole order.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.HasPolarDecay`: the condition above.
* `TauCeti.LaurentCoordinateAlgebra.extendPoisson`: the extension of a bracket satisfying it.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.continuous_extendPoisson`,
  `TauCeti.LaurentCoordinateAlgebra.extendPoisson_ofMvPolynomial`,
  `TauCeti.LaurentCoordinateAlgebra.eq_extendPoisson`: the extension is jointly continuous,
  restricts to the given bracket, and is the only bracket with these properties, even among those
  continuous only in each variable.
* `TauCeti.LaurentCoordinateAlgebra.hasPolarDecay_iff_exists`: the condition is necessary.
* `TauCeti.LaurentCoordinateAlgebra.forall_proj_extendPoisson_eq_zero_iff`: whether the ideal of the
  tuples with poles of order at most `N` is closed under the bracket is tested on the coordinates.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2, for the Poisson structure on the space of connections on the
  punctured disc, whose topological algebra of functions is of this kind.
-/

public section

open Filter MvPolynomial Topology

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k : Type*} [CommRing k]

/-- The condition on a Poisson bracket on the polynomials in the coordinates `q_(i,j)`, `j ∈ ℤ`,
for the bracket to extend continuously to the coordinate algebra of Laurent tuples: in every stage
the brackets of the coordinates vanish when both pole orders are high, and also when one coordinate
is fixed and the pole order of the other is high. -/
structure HasPolarDecay (π : PoissonBracket k (MvPolynomial (ι × ℤ) k)) : Prop where
  /-- In every stage, two coordinates of high pole order have zero bracket. -/
  exists_proj_X_X_eq_zero (N : ℕ) : ∃ M : ℕ, ∀ p q : ι × ℤ, p.2 < -(M : ℤ) → q.2 < -(M : ℤ) →
    proj N (ofMvPolynomial ι k (π (X p) (X q))) = 0
  /-- In every stage, a fixed coordinate has zero bracket with those of high pole order. -/
  exists_proj_X_eq_zero (p : ι × ℤ) (N : ℕ) : ∃ M : ℕ, ∀ q : ι × ℤ, q.2 < -(M : ℤ) →
    proj N (ofMvPolynomial ι k (π (X p) (X q))) = 0

/-- A derivation of the polynomial algebra which sends the coordinates of pole order above `M` to
elements vanishing in the stage `N ≤ M` does so with all polynomials vanishing in the stage `M`. -/
private theorem proj_derivation_eq_zero {N M : ℕ} (hNM : N ≤ M)
    (δ : Derivation k (MvPolynomial (ι × ℤ) k) (MvPolynomial (ι × ℤ) k))
    (hδ : ∀ q : ι × ℤ, q.2 < -(M : ℤ) → proj N (ofMvPolynomial ι k (δ (X q))) = 0)
    {f : MvPolynomial (ι × ℤ) k} (hf : proj M (ofMvPolynomial ι k f) = 0) :
    proj N (ofMvPolynomial ι k (δ f)) = 0 := by
  rw [proj_ofMvPolynomial_eq_zero_iff] at hf ⊢
  refine δ.apply_mem_of_mem_span (Ideal.span_mono <| Set.image_mono fun q hq ↦ ?_) ?_ hf
  · simp only [Set.mem_ofPred_eq] at hq ⊢
    omega
  · rintro _ ⟨q, hq, rfl⟩
    exact proj_ofMvPolynomial_eq_zero_iff.1 (hδ q hq)

/-- If the brackets of the coordinates of pole order above `M` vanish in the stage `N ≤ M`, then so
do the brackets of the polynomials vanishing in the stage `M`. -/
private theorem proj_apply_apply_eq_zero {N M : ℕ} (hNM : N ≤ M)
    {π : PoissonBracket k (MvPolynomial (ι × ℤ) k)}
    (h : ∀ p q : ι × ℤ, p.2 < -(M : ℤ) → q.2 < -(M : ℤ) →
      proj N (ofMvPolynomial ι k (π (X p) (X q))) = 0)
    {f g : MvPolynomial (ι × ℤ) k} (hf : proj M (ofMvPolynomial ι k f) = 0)
    (hg : proj M (ofMvPolynomial ι k g) = 0) : proj N (ofMvPolynomial ι k (π f g)) = 0 := by
  refine proj_derivation_eq_zero hNM (π f) (fun q hq ↦ ?_) hg
  rw [← π.apply_skew, map_neg, map_neg, neg_eq_zero]
  exact proj_derivation_eq_zero hNM (π (X q)) (fun p hp ↦ h q p hq hp) hf

namespace HasPolarDecay

variable {π : PoissonBracket k (MvPolynomial (ι × ℤ) k)} (hπ : HasPolarDecay π)
include hπ

/-- In every stage, two polynomials vanishing in a sufficiently high stage have zero bracket. -/
theorem exists_proj_apply_apply_eq_zero (N : ℕ) : ∃ M : ℕ, ∀ f g : MvPolynomial (ι × ℤ) k,
    proj M (ofMvPolynomial ι k f) = 0 → proj M (ofMvPolynomial ι k g) = 0 →
      proj N (ofMvPolynomial ι k (π f g)) = 0 := by
  obtain ⟨M, hM⟩ := hπ.exists_proj_X_X_eq_zero N
  exact ⟨max M N, fun f g ↦ proj_apply_apply_eq_zero (le_max_right M N)
    fun p q hp hq ↦ hM p q (by omega) (by omega)⟩

/-- In every stage, a fixed polynomial has zero bracket with the polynomials vanishing in a
sufficiently high stage. -/
theorem exists_proj_apply_eq_zero (f : MvPolynomial (ι × ℤ) k) (N : ℕ) :
    ∃ M : ℕ, ∀ g : MvPolynomial (ι × ℤ) k, proj M (ofMvPolynomial ι k g) = 0 →
      proj N (ofMvPolynomial ι k (π f g)) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun g _ ↦ by simp [PoissonBracket.map_C]⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨M₁, h₁⟩ := h₁
    obtain ⟨M₂, h₂⟩ := h₂
    exact ⟨max M₁ M₂, fun g hg ↦ by
      simp [h₁ g (proj_eq_zero_of_le (le_max_left _ _) hg),
        h₂ g (proj_eq_zero_of_le (le_max_right _ _) hg)]⟩
  | mul_X f p hf =>
    obtain ⟨M₁, h₁⟩ := hf
    obtain ⟨M₂, h₂⟩ := hπ.exists_proj_X_eq_zero p N
    refine ⟨max M₁ (max M₂ N), fun g hg ↦ ?_⟩
    have h := proj_derivation_eq_zero (N := N) (by omega) (π (X p))
      (fun q hq ↦ h₂ q (by omega)) hg
    simp [h, h₁ g (proj_eq_zero_of_le (le_max_left _ _) hg)]

/-- The bracket is jointly continuous for the topology which the polynomials inherit from the
coordinate algebra. -/
private theorem continuous_ofMvPolynomial_apply [TopologicalSpace (MvPolynomial (ι × ℤ) k)]
    (hi : IsInducing (ofMvPolynomial ι k)) :
    Continuous fun p : MvPolynomial (ι × ℤ) k × MvPolynomial (ι × ℤ) k ↦
      ofMvPolynomial ι k (π p.1 p.2) := by
  have : IsTopologicalAddGroup (MvPolynomial (ι × ℤ) k) := hi.isTopologicalAddGroup _
  have h0 : (𝓝 (0 : MvPolynomial (ι × ℤ) k)).HasBasis (fun _ : ℕ ↦ True)
      fun N ↦ {f | proj N (ofMvPolynomial ι k f) = 0} := by
    rw [hi.nhds_eq_comap, map_zero]
    exact hasBasis_nhds_zero.comap _
  let B : MvPolynomial (ι × ℤ) k →+ MvPolynomial (ι × ℤ) k →+ LaurentCoordinateAlgebra ι k :=
    AddMonoidHom.mk' (fun f ↦ AddMonoidHom.mk' (fun g ↦ ofMvPolynomial ι k (π f g))
      fun _ _ ↦ by simp) fun _ _ ↦ by ext; simp
  refine continuous_of_continuousAt_zero₂ B ?_ (fun f ↦ ?_) (fun g ↦ ?_)
  · rw [ContinuousAt, nhds_prod_eq, map_zero, (h0.prod_self).tendsto_iff hasBasis_nhds_zero]
    intro N _
    obtain ⟨M, hM⟩ := hπ.exists_proj_apply_apply_eq_zero N
    exact ⟨M, trivial, fun p hp ↦ hM p.1 p.2 hp.1 hp.2⟩
  · rw [ContinuousAt, map_zero, h0.tendsto_iff hasBasis_nhds_zero]
    intro N _
    obtain ⟨M, hM⟩ := hπ.exists_proj_apply_eq_zero f N
    exact ⟨M, trivial, hM⟩
  · rw [ContinuousAt, map_zero, zero_apply, h0.tendsto_iff hasBasis_nhds_zero]
    intro N _
    obtain ⟨M, hM⟩ := hπ.exists_proj_apply_eq_zero g N
    refine ⟨M, trivial, fun f hf ↦ ?_⟩
    simpa [B, ← π.apply_skew f g] using hM f hf

end HasPolarDecay

variable {π : PoissonBracket k (MvPolynomial (ι × ℤ) k)} (hπ : HasPolarDecay π)

/-- The Poisson bracket on the coordinate algebra of Laurent tuples extending by continuity a
bracket on the polynomials in the coordinates whose values on the coordinates decay. -/
noncomputable def extendPoisson : PoissonBracket k (LaurentCoordinateAlgebra ι k) :=
  letI : TopologicalSpace (MvPolynomial (ι × ℤ) k) :=
    .induced (ofMvPolynomial ι k) inferInstance
  π.extend (i := ofMvPolynomial ι k) ⟨⟨rfl⟩, denseRange_ofMvPolynomial⟩
    (hπ.continuous_ofMvPolynomial_apply ⟨rfl⟩)

/-- The extended bracket is jointly continuous. -/
theorem continuous_extendPoisson :
    Continuous fun p : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
      extendPoisson hπ p.1 p.2 :=
  letI : TopologicalSpace (MvPolynomial (ι × ℤ) k) :=
    .induced (ofMvPolynomial ι k) inferInstance
  PoissonBracket.continuous_extend ..

/-- The extended bracket restricts to the given bracket on polynomials. -/
@[simp]
theorem extendPoisson_ofMvPolynomial (f g : MvPolynomial (ι × ℤ) k) :
    extendPoisson hπ (ofMvPolynomial ι k f) (ofMvPolynomial ι k g) =
      ofMvPolynomial ι k (π f g) :=
  letI : TopologicalSpace (MvPolynomial (ι × ℤ) k) :=
    .induced (ofMvPolynomial ι k) inferInstance
  PoissonBracket.extend_apply_apply ..

/-- The bracket of a coordinate and a polynomial. -/
@[simp]
theorem extendPoisson_coord_ofMvPolynomial (i : ι) (j : ℤ) (g : MvPolynomial (ι × ℤ) k) :
    extendPoisson hπ (coord i j) (ofMvPolynomial ι k g) = ofMvPolynomial ι k (π (X (i, j)) g) := by
  simpa only [ofMvPolynomial_X] using extendPoisson_ofMvPolynomial hπ (X (i, j)) g

/-- The bracket of a polynomial and a coordinate. -/
@[simp]
theorem extendPoisson_ofMvPolynomial_coord (f : MvPolynomial (ι × ℤ) k) (i : ι) (j : ℤ) :
    extendPoisson hπ (ofMvPolynomial ι k f) (coord i j) = ofMvPolynomial ι k (π f (X (i, j))) := by
  simpa only [ofMvPolynomial_X] using extendPoisson_ofMvPolynomial hπ f (X (i, j))

/-- The bracket of two coordinates. -/
@[simp]
theorem extendPoisson_coord_coord (i i' : ι) (j j' : ℤ) :
    extendPoisson hπ (coord i j) (coord i' j') =
      ofMvPolynomial ι k (π (X (i, j)) (X (i', j'))) := by
  simpa only [ofMvPolynomial_X] using extendPoisson_ofMvPolynomial hπ (X (i, j)) (X (i', j'))

/-- The inclusion of the polynomials is a Poisson homomorphism. -/
theorem isPoissonHom_ofMvPolynomial :
    PoissonBracket.IsPoissonHom π (extendPoisson hπ) (ofMvPolynomial ι k) :=
  PoissonBracket.isPoissonHom_iff.2 fun f g ↦ (extendPoisson_ofMvPolynomial hπ f g).symm

/-- **Coisotropy of the tuples with bounded poles is tested on coordinates.** The ideal of the
functions vanishing on the tuples with poles of order at most `N` is closed under the bracket
exactly when it contains the brackets of the coordinates of pole order above `N`. -/
theorem forall_proj_extendPoisson_eq_zero_iff (N : ℕ) :
    (∀ f g : LaurentCoordinateAlgebra ι k, proj N f = 0 → proj N g = 0 →
      proj N (extendPoisson hπ f g) = 0) ↔
      ∀ p q : ι × ℤ, p.2 < -(N : ℤ) → q.2 < -(N : ℤ) →
        proj N (ofMvPolynomial ι k (π (X p) (X q))) = 0 := by
  refine ⟨fun h p q hp hq ↦ ?_, fun h f g hf hg ↦ ?_⟩
  · simpa only [extendPoisson_coord_coord] using
      h _ _ (proj_coord_of_lt p.1 hp) (proj_coord_of_lt q.1 hq)
  -- approximate `f` and `g` by polynomials vanishing in the stage `N`
  have hlim := ((continuous_extendPoisson hπ).tendsto (f, g)).comp
    ((tendsto_stageLift_proj f).prodMk_nhds (tendsto_stageLift_proj g))
  obtain ⟨M, hM, hNM⟩ := (((hasBasis_nhds_zero.nhds_of_zero _).tendsto_right_iff.1 hlim N
    trivial).and (eventually_ge_atTop N)).exists
  have happrox {x : LaurentCoordinateAlgebra ι k} (hx : proj N x = 0) :
      proj N (ofMvPolynomial ι k (rename Subtype.val (proj M x))) = 0 := by
    rw [ofMvPolynomial_rename_val, proj_stageLift_of_le hNM, stageRestrict_proj, hx]
  have h0 := proj_apply_apply_eq_zero le_rfl h (happrox hf) (happrox hg)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sub, sub_eq_zero] at hM
  rw [← hM, ← h0, ← extendPoisson_ofMvPolynomial hπ, ofMvPolynomial_rename_val,
    ofMvPolynomial_rename_val]
  simp only [Function.comp_apply]

/-- A Poisson bracket on the coordinate algebra which is continuous in each variable is determined
by the brackets of the coordinates. -/
theorem poissonBracket_ext {ρ ρ' : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
    (hρ : ∀ f, Continuous (ρ f)) (hρ' : ∀ f, Continuous (ρ' f))
    (h : ∀ p q : ι × ℤ, ρ (coord p.1 p.2) (coord q.1 q.2) = ρ' (coord p.1 p.2) (coord q.1 q.2)) :
    ρ = ρ' :=
  PoissonBracket.ext_of_dense_adjoin dense_adjoin_range_coord hρ hρ' <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact h p q

/-- The extended bracket is the only one which is continuous in each variable and has the given
brackets of the coordinates. -/
theorem eq_extendPoisson {ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k)}
    (hρ : ∀ f, Continuous (ρ f))
    (h : ∀ p q : ι × ℤ, ρ (coord p.1 p.2) (coord q.1 q.2) =
      ofMvPolynomial ι k (π (X p) (X q))) : ρ = extendPoisson hπ :=
  poissonBracket_ext hρ (fun f ↦ (continuous_extendPoisson hπ).comp (.prodMk_right f)) fun p q ↦ by
    rw [h, extendPoisson_coord_coord]

/-- A Poisson bracket on the polynomials in the coordinates extends to a jointly continuous Poisson
bracket on the coordinate algebra exactly when it has polar decay. -/
theorem hasPolarDecay_iff_exists :
    HasPolarDecay π ↔ ∃ ρ : PoissonBracket k (LaurentCoordinateAlgebra ι k),
      (Continuous fun p : LaurentCoordinateAlgebra ι k × LaurentCoordinateAlgebra ι k ↦
        ρ p.1 p.2) ∧ PoissonBracket.IsPoissonHom π ρ (ofMvPolynomial ι k) := by
  refine ⟨fun hπ ↦ ⟨_, continuous_extendPoisson hπ, isPoissonHom_ofMvPolynomial hπ⟩, ?_⟩
  rintro ⟨ρ, hρ, hπρ⟩
  refine ⟨fun N ↦ ?_, fun p N ↦ ?_⟩
  · have h := hρ.tendsto (0, 0)
    rw [nhds_prod_eq, map_zero, hasBasis_nhds_zero.prod_self.tendsto_iff hasBasis_nhds_zero] at h
    obtain ⟨M, -, hM⟩ := h N trivial
    refine ⟨M, fun p q hp hq ↦ ?_⟩
    rw [hπρ.map_apply, ofMvPolynomial_X, ofMvPolynomial_X]
    exact hM (coord p.1 p.2, coord q.1 q.2) ⟨proj_coord_of_lt _ hp, proj_coord_of_lt _ hq⟩
  · have h := (hρ.comp (Continuous.prodMk_right (coord p.1 p.2))).tendsto 0
    simp only [Function.comp_apply, map_zero] at h
    obtain ⟨M, -, hM⟩ := (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).1 h N trivial
    refine ⟨M, fun q hq ↦ ?_⟩
    rw [hπρ.map_apply, ofMvPolynomial_X, ofMvPolynomial_X]
    exact hM (coord q.1 q.2) (proj_coord_of_lt _ hq)

end TauCeti.LaurentCoordinateAlgebra
