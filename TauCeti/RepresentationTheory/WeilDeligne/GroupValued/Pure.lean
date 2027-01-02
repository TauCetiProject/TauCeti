/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.GroupValued
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Pure
public import TauCeti.RepresentationTheory.WeilDeligne.Subquotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Generator
import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex

/-!
# Purity of Weil–Deligne parameters with values in an affine group

Let `(φ, N)` be a Weil–Deligne parameter with values in an affine group `G` over a field `E` of
characteristic zero (`TauCeti.GroupWeilDeligneParameter`). It is **pure** if for every
finite-dimensional algebraic representation `ρ` of `G` the linear parameter `ρ ∘ (φ, N)` is pure of
weight `0`: a geometric Frobenius lift acts on the graded piece of degree `a` of the monodromy
filtration of `dρ(N)` with eigenvalues that are Weil `q`-numbers of weight `a`.

For `G` the L-group of a semisimple group this is the arithmetic form of the purity condition in the
references. For a group with a central torus it is a strong condition, since it also forces every
character of `G` to have weight `0` on the Frobenius lifts: for `G = 𝔾ₘ`, the parameter with `N = 0`
that sends a geometric Frobenius lift to `q` is not pure, although its composite with the identity
character is pure of weight `2`.

The definition involves all representations. If `G` is linearly reductive and `q ≥ 2`, then **one
faithful representation suffices**
(`TauCeti.GroupWeilDeligneParameter.isPure_iff_of_isFaithful`, where `H` and the representation lie
in the universe of `E`). In fact, every representation is then a direct summand of a finite direct
sum of tensor powers of `V ⊕ Vᵛ`, for `V` faithful, and purity of weight `0` passes to duals, direct
sums, tensor products and direct summands. In particular, for `G = GLₙ` and `q ≥ 2` the definition
gives back purity of weight `0` (`TauCeti.GroupWeilDeligneParameter.isPure_ofLinear_iff`). The
condition on `q` enters through the trivial representation: a Frobenius lift acts on it with
eigenvalue `1`, which is a Weil `q`-number only for `q ≥ 2`.

The hypothesis that `G` is linearly reductive cannot be dropped, because purity does not pass to
subquotients. Let `B` be the group of upper triangular matrices in `SL₂`, let `N` be the elementary
matrix `E₁₂`, and let a geometric Frobenius lift act by `diag(q^(-1/2), q^(1/2))`. On the standard
representation of `B`, which is faithful, this parameter is pure of weight `0`, but its image under
the character `diag(t, t⁻¹) ↦ t` of `B` has weight `-1`.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.IsPure`: purity of a parameter with values in an affine group.

## Main results

* `TauCeti.GroupWeilDeligneParameter.IsPure.one_lt`: a pure parameter with a geometric Frobenius
  lift has `q > 1`.
* `TauCeti.GroupWeilDeligneParameter.isPure_algebraicComp_conj_iff`,
  `TauCeti.GroupWeilDeligneParameter.isPure_conj_iff`: invariance under conjugation.
* `TauCeti.GroupWeilDeligneParameter.IsPure.map`: morphisms of affine groups preserve purity.
* `TauCeti.GroupWeilDeligneParameter.isPure_of_forall_exists_hom_surjective`: purity, if every
  composite with a representation is a quotient of a pure one.
* `TauCeti.GroupWeilDeligneParameter.isPure_map_iff_of_isRightTransversal`: the homomorphism from a
  subgroup of finite index, with a transversal of rational points, reflects purity. The groups are
  arbitrary affine groups.
* `TauCeti.GroupWeilDeligneParameter.isPure_iff_of_isFaithful`: for a linearly reductive group
  and `q ≥ 2`, purity is tested on one faithful representation.
* `TauCeti.GroupWeilDeligneParameter.isPure_of_isPure_gradedPiece`: purity from a stable filtration
  of a faithful representation with pure graded pieces, on which a point of the group that is itself
  pure of weight `0` has the same weights.
* `TauCeti.GroupWeilDeligneParameter.isPure_map_iff_of_surjective`: a closed immersion of a
  linearly reductive group into an affine group reflects purity.
* `TauCeti.GroupWeilDeligneParameter.isPure_ofLinear_iff`: for `q ≥ 2`, purity of a parameter with
  values in `GLₙ` is purity of weight `0` of the linear parameter.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom`: a pure parameter with finite inertia
  image is geometric. The value at one geometric Frobenius lift is mixed without this condition
  (`TauCeti.GroupWeilDeligneParameter.IsPure.isMixedPoint`).

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.6.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

namespace TauCeti

open CategoryTheory Comodule Limits MonoidalCategory WithConv

universe u v w

namespace GroupWeilDeligneParameter

section Basic

variable {E : Type u} {W : Type*} {H : Type v} [Field E] [Algebra ℚ E] [Group W]
  [TopologicalSpace W] [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- A Weil–Deligne parameter with values in an affine group is **pure** if its composite with every
finite-dimensional algebraic representation of the group is pure of weight `0`. It is enough to
quantify over representations on spaces in the universe of the field, see
`TauCeti.GroupWeilDeligneParameter.IsPure.isPure_algebraicComp`. -/
def IsPure (D : GroupWeilDeligneParameter E W H deg q) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M],
    (D.algebraicComp M).IsPure 0

variable {D : GroupWeilDeligneParameter E W H deg q}

/-- Unfolded form of the definition of purity. -/
theorem isPure_iff_forall_comodule :
    D.IsPure ↔ ∀ (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M]
      [FiniteDimensional E M], (D.algebraicComp M).IsPure 0 :=
  Iff.rfl

/-- The composites with two isomorphic representations are pure of the same weights. The
isomorphism is given by a bijective morphism of comodules. -/
theorem isPure_algebraicComp_iff_of_bijective {M M' : Type*} [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] [AddCommGroup M'] [Module E M'] [Comodule E H M']
    [FiniteDimensional E M'] (f : Comodule.Hom E H M M') (hf : Function.Bijective f) {w : ℤ} :
    (D.algebraicComp M).IsPure w ↔ (D.algebraicComp M').IsPure w :=
  (WeilDeligneParameter.Iso.ofBijective (D.algebraicCompMap f)
    (by rwa [funext (D.algebraicCompMap_apply f)])).isPure_iff

/-- The composite of a pure parameter with a finite-dimensional algebraic representation, on a space
in any universe, is pure of weight `0`. -/
theorem IsPure.isPure_algebraicComp (h : D.IsPure) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] : (D.algebraicComp M).IsPure 0 := by
  let e := (Module.finBasis E M).equivFun
  let _ : Comodule E H (Fin (Module.finrank E M) → E) := Transport e
  exact (isPure_algebraicComp_iff_of_bijective (transportToHom e)
    (by simpa only [funext (transportToHom_apply e)] using e.bijective)).2 (h _)

/-- A pure parameter with values in an affine group and with a geometric Frobenius lift can only
exist for `q > 1`. -/
theorem IsPure.one_lt (h : D.IsPure) {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) : 1 < q :=
  -- The trivial representation is nonzero, so `WeilDeligneParameter.IsPure.one_lt` applies to it.
  let _ : Comodule E H E := Comodule.trivial (R := E) (C := H) (M := E)
  (h E).one_lt hΦ

/-- The composites of a parameter and of its conjugate with an algebraic representation are pure of
the same weights. -/
@[simp]
theorem isPure_algebraicComp_conj_iff (g : WithConv (H →ₐ[E] E)) (M : Type*) [AddCommGroup M]
    [Module E M] [Comodule E H M] [FiniteDimensional E M] {w : ℤ} :
    ((D.conj g).algebraicComp M).IsPure w ↔ (D.algebraicComp M).IsPure w :=
  (D.algebraicCompConjIso g M).isPure_iff.symm

/-- **Purity is invariant under conjugation.** -/
@[simp]
theorem isPure_conj_iff (g : WithConv (H →ₐ[E] E)) : (D.conj g).IsPure ↔ D.IsPure :=
  forall_congr' fun M ↦ forall₄_congr fun _ _ _ _ ↦ isPure_algebraicComp_conj_iff g M

/-- **Morphisms of affine groups preserve purity.** -/
theorem IsPure.map {H' : Type*} [CommRing H'] [HopfAlgebra E H'] (h : D.IsPure)
    (f : H' →ₐc[E] H) : (D.map f).IsPure := fun M _ _ _ _ ↦ by
  let _ : Comodule E H M := Corestrict f.toCoalgHom
  rw [D.map_algebraicComp_eq_algebraicComp_corestrict f M]
  exact h M

/-- **Purity from pure covers.** A parameter with values in an affine group is pure if its composite
with every finite-dimensional representation is a quotient of a linear parameter that is pure of
weight `0`. This is not immediate, since purity does not pass to quotients. The hypothesis for the
dual of a representation `M` says that the composite with `M` also embeds in a pure parameter. -/
theorem isPure_of_forall_exists_hom_surjective
    (h : ∀ (M : Type u) [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M],
      ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module E V) (_ : FiniteDimensional E V)
        (D₁ : WeilDeligneParameter E W V deg q) (p : D₁.Hom (D.algebraicComp M)),
        D₁.IsPure 0 ∧ Function.Surjective p) : D.IsPure := fun M _ _ _ _ ↦ by
  let _ : Comodule E H (Module.Dual E M) := Comodule.dual _ _ _
  obtain ⟨V₁, _, _, _, D₁, p, hD₁, hp⟩ := h M
  have hdual := h (Module.Dual E M)
  rw [algebraicComp_dual] at hdual
  obtain ⟨V₂, _, _, _, D₂, r, hD₂, hr⟩ := hdual
  refine hD₁.of_surjective_of_injective (D₂ := D₂.dual) (by simpa using hD₂) p hp
    (r.dual.comp (D.algebraicComp M).dualDualIso.toHom) fun x y hxy ↦ ?_
  refine (Module.evalEquiv E M).injective
    (LinearMap.dualMap_injective_of_surjective (f := r.toLinearMap) hr ?_)
  simpa [LinearMap.dualMap_apply'] using hxy

/-- **Purity is tested on a subgroup of finite index.** Let `G → G'` be a homomorphism of affine
groups, given by the map `f` of coordinate algebras, such that finitely many points of `G'` form a
right transversal of `G`. A parameter with values in `G` is pure exactly when its image in `G'` is.
The group `G` need not be linearly reductive: a representation of `G` is a quotient of the
restriction of the representation of `G'` induced from it. -/
theorem isPure_map_iff_of_isRightTransversal {H' ι : Type*} [CommRing H'] [HopfAlgebra E H']
    [Finite ι] {f : H' →ₐc[E] H} {s : ι → WithConv (H' →ₐ[E] E)} (hs : f.IsRightTransversal s) :
    (D.map f).IsPure ↔ D.IsPure := by
  refine ⟨fun h ↦ isPure_of_forall_exists_hom_surjective fun M _ _ _ _ ↦ ?_, fun h ↦ h.map f⟩
  have : FiniteDimensional E (induced f.toCoalgHom M) := .equiv (inducedEquivPi M hs).symm
  let _ := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  have hInd := h.isPure_algebraicComp (induced f.toCoalgHom M)
  rw [D.map_algebraicComp_eq_algebraicComp_corestrict f] at hInd
  refine ⟨_, inferInstance, inferInstance, this, _, D.algebraicCompMap (inducedEval f.toCoalgHom),
    hInd, ?_⟩
  rw [funext (D.algebraicCompMap_apply _)]
  exact inducedEval_surjective M hs

/-- **The value of a pure parameter at a geometric Frobenius lift is mixed**: on every algebraic
representation, its eigenvalues are Weil `q`-numbers of integer weight. -/
theorem IsPure.isMixedPoint (h : D.IsPure) {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    TauCeti.HopfAlgebra.IsMixedPoint (q : ℝ) (D.φ Φ) := by
  rw [TauCeti.HopfAlgebra.isMixedPoint_def]
  intro M _ _ _ _
  rw [← isMixed_basePointsRepresentation_iff, ← D.algebraicComp_r M]
  exact ((h M).isGradedPure hΦ).isMixed_of_isMonodromyFiltration
    (Module.End.isMonodromyFiltration_zero_monodromyFiltration (D.algebraicComp M).isNilpotent_N)

/-- **A pure parameter is geometric.** If the elements of degree `0` have finite image and there is
a geometric Frobenius lift `Φ`, then every eigenvalue of every `ρ(φ(w))` is a Weil `q`-number of
some integer weight. -/
theorem IsPure.isGeometricHom (h : D.IsPure) (hfin : (D.φ '' (deg.ker : Set W)).Finite) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    TauCeti.HopfAlgebra.IsGeometricHom D.φ (q : ℝ) := by
  have hrange : deg.range = Subgroup.zpowers (deg Φ) := by
    refine le_antisymm (fun x _ ↦ ?_) (by simp)
    exact Subgroup.mem_zpowers_iff.2 ⟨-x.toAdd, by rw [hΦ, ← ofAdd_zsmul]; simp⟩
  exact (TauCeti.HopfAlgebra.isGeometricHom_iff_isMixedPoint_apply hfin hrange).2
    (h.isMixedPoint hΦ)

end Basic

/-! ### Linearly reductive groups -/

section LinearlyReductive

variable {E : Type u} {W : Type*} {H : Type v} [Field E] [Algebra ℚ E] [Group W]
  [TopologicalSpace W] [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D : GroupWeilDeligneParameter E W H deg q}

omit [Algebra ℚ E] in
/-- Every finite-dimensional comodule is isomorphic to an object of `FGComoduleCat E H`, which has
the same matrix coefficients. -/
private theorem exists_fgComoduleCat_hom_bijective (M : Type u) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] :
    ∃ (Y : FGComoduleCat.{u, v, u} E H) (f : Comodule.Hom E H Y M), Function.Bijective f ∧
      matrixCoefficientSubalgebra (R := E) (C := H) (M := Y) =
        matrixCoefficientSubalgebra (R := E) (C := H) (M := M) :=
  -- The object `.of M` is `M` with its coaction, by definition (`FGComoduleCat.of_coact`).
  ⟨.of (R := E) (C := H) M, Comodule.Hom.id (R := E) (C := H) (M := M), Function.bijective_id, rfl⟩

/-- The composite with a finite direct sum is pure of weight `0` if those with the summands are. -/
private theorem isPure_algebraicComp_biproduct {ι : Type} [Finite ι]
    {F : ι → FGComoduleCat.{u, v, u} E H} (hF : ∀ j, (D.algebraicComp (F j)).IsPure 0) :
    (D.algebraicComp (⨁ F :)).IsPure 0 := by
  have := Fintype.ofFinite ι
  refine WeilDeligneParameter.isPure_of_sum_comp_eq_id hF
    (fun j ↦ D.algebraicCompMap (biproduct.ι F j).hom)
    (fun j ↦ D.algebraicCompMap (biproduct.π F j).hom) fun x ↦ ?_
  simp only [algebraicCompMap_apply]
  exact (FGComoduleCat.sum_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom (biproduct.total (f := F)) x)

/-- Purity of weight `0` passes to retracts of representations. -/
private theorem isPure_algebraicComp_of_retract {X Y : FGComoduleCat.{u, v, u} E H}
    (r : Retract Y X) (hX : (D.algebraicComp X).IsPure 0) : (D.algebraicComp Y).IsPure 0 := by
  refine WeilDeligneParameter.isPure_of_sum_comp_eq_id (ι := Unit) (fun _ ↦ hX)
    (fun _ ↦ D.algebraicCompMap r.r.hom) (fun _ ↦ D.algebraicCompMap r.i.hom) fun x ↦ ?_
  rw [Fintype.sum_unique, algebraicCompMap_apply, algebraicCompMap_apply]
  exact ConcreteCategory.congr_hom r.retract x

/-- **Closed immersions of linearly reductive groups reflect purity.** Let `G → G'` be a closed
immersion of affine groups, given by a surjective map `f` of coordinate algebras, and let `G` be
linearly reductive. A parameter with values in `G` is pure exactly when its image in `G'` is. -/
theorem isPure_map_iff_of_surjective {H' : Type*} [CommRing H'] [HopfAlgebra E H']
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} E H) {f : H' →ₐc[E] H}
    (hf : Function.Surjective f) : (D.map f).IsPure ↔ D.IsPure := by
  refine ⟨fun h M _ _ _ _ ↦ ?_, fun h ↦ h.map f⟩
  obtain ⟨Y, g, hg, -⟩ := exists_fgComoduleCat_hom_bijective (E := E) (H := H) M
  -- Every representation of `G` is a direct summand of a restricted representation `X` of `G'`.
  obtain ⟨X, ⟨r⟩⟩ := f.toCoalgHom.exists_retract_corestrict_of_isLinearlyReductive hf hH Y
  refine (isPure_algebraicComp_iff_of_bijective g hg).1 (isPure_algebraicComp_of_retract r ?_)
  have hX := h X
  rw [D.map_algebraicComp_eq_algebraicComp_corestrict f X] at hX
  -- The object `(FGComoduleCat.corestrict f).obj X` is `X` with the coaction `Corestrict`, by
  -- definition (`FGComoduleCat.corestrict_obj_coact`).
  exact hX

end LinearlyReductive

/-! ### One faithful representation suffices -/

section Faithful

variable {E H : Type u} {W : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H] {deg : W →* Multiplicative ℤ} {q : ℕ}
  {D : GroupWeilDeligneParameter E W H deg q}

/-- For `q ≥ 2`, the composite with the trivial representation is pure of weight `0`. -/
private theorem isPure_algebraicComp_tensorUnit (hq : 1 < q) :
    (D.algebraicComp (𝟙_ (FGComoduleCat.{u, u, u} E H) :)).IsPure 0 := by
  -- The coaction of the unit object is the trivial one, by definition.
  let _ : Comodule E H E := Comodule.trivial (R := E) (C := H) (M := E)
  have htriv (x : E) := Comodule.trivial_coact_apply (R := E) (C := H) x
  refine (isPure_algebraicComp_iff_of_bijective (M := (𝟙_ (FGComoduleCat.{u, u, u} E H) :))
    (Comodule.Hom.id (R := E) (C := H) (M := E)) Function.bijective_id).2 ?_
  have hN : (D.algebraicComp E).N = 0 := LinearMap.ext fun x ↦ by
    rw [algebraicComp_N, differential_eq_zero_of_coact_eq_tmul_one (htriv x), LinearMap.zero_apply]
  refine (WeilDeligneParameter.isPure_iff_of_N_eq_zero hN).2 fun Φ _ ↦ ?_
  have hr : (D.algebraicComp E).r Φ = (1 : E) • 1 := LinearMap.ext fun x ↦ by
    rw [algebraicComp_r, basePointsRepresentation_eq_of_coact_eq_tmul_one x (htriv x), one_smul,
      one_apply_eq_self]
  rw [hr]
  exact isPure_smul_one (isWeilNumber_one (by exact_mod_cast hq))

/-- If the composites with `X` and `Y` are pure of weight `0`, so is the composite with
`X ⊗ Y`. -/
private theorem isPure_algebraicComp_tensorObj {X Y : FGComoduleCat.{u, u, u} E H}
    (hX : (D.algebraicComp X).IsPure 0) (hY : (D.algebraicComp Y).IsPure 0) :
    (D.algebraicComp (X ⊗ Y :)).IsPure 0 := by
  -- The coaction of `X ⊗ Y` is the one of `Comodule.tensor`, by definition.
  let _ : Comodule E H (TensorProduct E X Y) := Comodule.tensor _ _ _ _
  refine (isPure_algebraicComp_iff_of_bijective
    (Comodule.Hom.id (R := E) (C := H) (M := TensorProduct E X Y)) Function.bijective_id).2 ?_
  rw [algebraicComp_tensor]
  simpa using hX.tensor hY

/-- If the composite with `X` is pure of weight `0`, so are the composites with its tensor
powers. -/
private theorem isPure_algebraicComp_tensorPow (hq : 1 < q) {X : FGComoduleCat.{u, u, u} E H}
    (hX : (D.algebraicComp X).IsPure 0) (n : ℕ) : (D.algebraicComp (tensorPow X n :)).IsPure 0 := by
  induction n with
  | zero => rw [tensorPow_zero]; exact isPure_algebraicComp_tensorUnit hq
  | succ n ih => rw [tensorPow_succ]; exact isPure_algebraicComp_tensorObj hX ih

/-- Let `G` be linearly reductive and let `X` be a representation whose matrix coefficients generate
the coordinate algebra. If the composite with `X` is pure of weight `0`, then so is the composite
with every representation. -/
private theorem isPure_algebraicComp_of_matrixCoefficientSubalgebra_eq_top
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
    {X : FGComoduleCat.{u, u, u} E H}
    (htop : matrixCoefficientSubalgebra (R := E) (C := H) (M := X) = ⊤)
    (hX : (D.algebraicComp X).IsPure 0) (Y : FGComoduleCat.{u, u, u} E H) :
    (D.algebraicComp Y).IsPure 0 := by
  obtain ⟨ι, _, r, Z, i, p, hi, hp⟩ :=
    FGComoduleCat.exists_mono_epi_tensorPow_of_matrixCoefficientSubalgebra_eq_top htop Y
  obtain ⟨s⟩ :=
    FGComoduleCat.nonempty_retract_of_isCompletelyReducible hH.isCompletelyReducible i p
  exact isPure_algebraicComp_of_retract s
    (isPure_algebraicComp_biproduct fun j ↦ isPure_algebraicComp_tensorPow hq hX (r j))

/-- **Purity is tested on one faithful representation.** Let `G` be linearly reductive, let
`q ≥ 2`, and let `V` be a faithful finite-dimensional algebraic representation of `G`. A parameter
with values in `G` is pure exactly when its composite with `V` is pure of weight `0`. -/
theorem isPure_iff_of_isFaithful (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
    {V : Type u} [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) :
    D.IsPure ↔ (D.algebraicComp V).IsPure 0 := by
  refine ⟨fun h ↦ h V, fun h M _ _ _ _ ↦ ?_⟩
  let _ : Comodule E H (Module.Dual E V) := Comodule.dual _ _ _
  let _ : Comodule E H (V × Module.Dual E V) := Comodule.Prod
  -- The matrix coefficients of `V ⊕ Vᵛ` generate `H`, and the composite with it is pure.
  have hprod : (D.algebraicComp (V × Module.Dual E V)).IsPure 0 := by
    rw [algebraicComp_prod, algebraicComp_dual]
    exact WeilDeligneParameter.isPure_prod_iff.2 ⟨h, by simpa using h⟩
  obtain ⟨X, f, hf, hfX⟩ := exists_fgComoduleCat_hom_bijective (E := E) (H := H)
    (V × Module.Dual E V)
  obtain ⟨Y, g, hg, -⟩ := exists_fgComoduleCat_hom_bijective (E := E) (H := H) M
  have htop := (isFaithful_iff_matrixCoefficientSubalgebra_prod_dual_eq_top (H := H)
    (Module.finBasis E V)).1 hV
  exact (isPure_algebraicComp_iff_of_bijective g hg).1
    (isPure_algebraicComp_of_matrixCoefficientSubalgebra_eq_top hH hq (hfX.trans htop)
      ((isPure_algebraicComp_iff_of_bijective f hf).2 hprod) Y)

/-- **Purity from pure graded pieces.** Let `q ≥ 2`, let `G` be linearly reductive, let `V` be a
faithful finite-dimensional representation of `G`, and let `F` be a finite increasing filtration of
`V` by subspaces stable under the parameter `D`, whose graded pieces of degree `a` are pure of
weight `w + a`. If some point `γ` of `G` is pure of weight `w + a` on `F a ⧸ F (a - 1)` for all `a`,
for example a Frobenius element at another place, and is also pure of weight `0` on `V`, then `D` is
pure. -/
theorem isPure_of_isPure_gradedPiece {V : Type u} [AddCommGroup V] [Module E V] [Comodule E H V]
    [FiniteDimensional E V] {q' : ℝ} {w a₀ b₀ : ℤ} {F : ℤ → Submodule E V}
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) (hq : 1 < q)
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) {γ : WithConv (H →ₐ[E] E)}
    (hγ : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := E) (H := H) V γ))
    (hγ₀ : TauCeti.IsPure q' 0 (Comodule.basePointsRepresentation (R := E) (H := H) V γ))
    (hr : ∀ g a, F a ≤ (F a).comap ((D.algebraicComp V).r g))
    (hN : ∀ a, F a ≤ (F a).comap (D.algebraicComp V).N)
    (hD : ∀ a, ((D.algebraicComp V).gradedPiece F hr hN a).IsPure (w + a)) : D.IsPure := by
  -- The filtration jumps from `0` to `V` at the step `-w`.
  obtain ⟨hbot, htop⟩ :=
    hγ.eq_bot_and_eq_top_of_isPure hF ha₀ hb₀ (c := -w) (by rwa [add_neg_cancel])
  rw [isPure_iff_of_isFaithful hH hq hV, ← add_neg_cancel w]
  exact ((D.algebraicComp V).gradedPieceIsoOfEqBotOfEqTop hr hN (hbot _ (by omega))
    (htop _ le_rfl)).isPure_iff.mpr (hD (-w))

/-- **For `GLₙ` purity is purity of weight `0`** of the linear parameter, for `q ≥ 2`. -/
theorem isPure_ofLinear_iff (hq : 1 < q) {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {n : ℕ} (D : WeilDeligneParameter E W V deg q)
    (b : Module.Basis (Fin n) E V) : (ofLinear D b).IsPure ↔ D.IsPure 0 := by
  have : CharZero E := algebraRat.charZero E
  let _ := GeneralLinear.standardComodule (R := E) (n := n)
  rw [isPure_iff_of_isFaithful (GeneralLinear.isLinearlyReductive_coordinateHopfAlgebra E n) hq
    (GeneralLinear.isFaithful_standardComodule E n)]
  exact (D.algebraicCompStandardIso b).isPure_iff.symm

end Faithful

end GroupWeilDeligneParameter

end TauCeti
