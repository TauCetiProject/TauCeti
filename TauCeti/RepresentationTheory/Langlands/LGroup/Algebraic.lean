/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology

/-!
# Algebraic homomorphisms from `SL₂` to the L-group

Let a group `W` act on an affine group `G = Spec H` over a commutative ring `k` through
`σ : W →* Aut H`. A homomorphism `SL₂(k) →* G(k) ⋊ W` is *algebraic* if it comes from a homomorphism
`SL₂ → G` of affine groups. Langlands parameters and Arthur parameters are required to be algebraic
on their `SL₂` factors.

## Main definitions

* `TauCeti.Langlands.LGroup.algebraicHom`: the homomorphism from `SL₂(k)` to the L-group given by a
  homomorphism `SL₂ → G`.
* `TauCeti.Langlands.LGroup.IsAlgebraic`: algebraic homomorphisms from `SL₂(k)` to the L-group.

## Main results

* `TauCeti.Langlands.LGroup.algebraicHom_diag2nUnit`: the value at `diag(u, u⁻¹)`, in terms of the
  simple coroot of `SL₂`.
* `TauCeti.Langlands.LGroup.toFiniteForm_algebraicHom`: the image in a finite form `G ⋊ Q`.
* `TauCeti.Langlands.LGroup.IsAlgebraic.continuous`: algebraic homomorphisms are continuous.
* `TauCeti.Langlands.LGroup.IsAlgebraic.conj`: algebraic homomorphisms are stable under conjugation
  by elements of the L-group.
* `TauCeti.Langlands.LGroup.IsAlgebraic.isSemisimple_mul_diag2nUnit_iff`: multiplication by a
  commuting value at a diagonal matrix preserves and reflects semisimple elements of the L-group.
* `TauCeti.Langlands.LGroup.IsAlgebraic.map` and
  `TauCeti.Langlands.LGroup.isAlgebraic_map_comp_iff_of_surjective`: homomorphisms of L-groups
  preserve algebraic homomorphisms, and closed immersions over an infinite field detect them among
  the homomorphisms with values in `G(k)`.
* `TauCeti.Langlands.LGroup.exists_continuous_map_comp_eq_of_surjective`: a continuous homomorphism
  to the L-group of `G'` with coordinates in a closed subgroup `G` lifts to the L-group of `G`.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H}

variable (σ) in
/-- The homomorphism from `SL₂(k)` to the L-group `G(k) ⋊ W` given on points by a homomorphism
`SL₂ → G` of affine groups, which in turn is given by its map `f` on coordinates. -/
def algebraicHom (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) : SL(2, k) →* LGroup σ k :=
  inl.comp (ArthurHom.ofSl2 W f).sl2Points

@[simp]
theorem algebraicHom_apply (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (s : SL(2, k)) :
    algebraicHom σ f s = inl (BialgHom.mapDomain f.hom
      ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)) :=
  congrArg inl (ArthurHom.sl2Points_ofSl2_apply f s)

/-- The trivial homomorphism `SL₂ → G` of affine groups gives the trivial homomorphism. -/
-- Match the trivial homomorphism before `CommHopfAlgCat.ofHom_comp` expands it into two arrows.
@[simp↓]
theorem algebraicHom_unitBialgHom_comp_counitBialgHom :
    algebraicHom σ (CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H))) = 1 :=
  MonoidHom.ext fun s ↦ by
    rw [algebraicHom_apply, CommHopfAlgCat.hom_ofHom,
      BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, map_one, one_apply]

/-- The conjugate of the homomorphism given by `f : SL₂ → G` by a point `g` of `G` is given by the
conjugate `g • f`. -/
theorem algebraicHom_smul (g : WithConv (H →ₐ[k] k))
    (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    algebraicHom σ (g • f) = (MulAut.conj (inl g)).toMonoidHom.comp (algebraicHom σ f) := by
  refine MonoidHom.ext fun s ↦ ?_
  have h := ArthurHom.sl2Points_smul_apply g (ArthurHom.ofSl2 W f) s
  rw [ArthurHom.smul_ofSl2, ArthurHom.sl2Points_ofSl2_apply, ArthurHom.sl2Points_ofSl2_apply] at h
  simp [algebraicHom_apply, h, -BialgHom.mapDomain_apply]

/-- The value at `diag(u, u⁻¹)` of the homomorphism given by `f : SL₂ → G` is the image under `f` of
the value at `u` of the simple coroot of `SL₂`. -/
theorem algebraicHom_diag2nUnit (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (u : kˣ) :
    algebraicHom σ f (diag2nUnit zero_ne_one u) = inl (BialgHom.mapDomain f.hom
      (Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) u)) := by
  rw [algebraicHom_apply, ← SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero
    (R := k), MulEquiv.symm_apply_apply]

/-- The comparison with a finite form `G ⋊ Q` takes the homomorphism given by `f : SL₂ → G` to the
map on points of the composite `SL₂ → G → G ⋊ Q`. -/
theorem toFiniteForm_algebraicHom {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q}
    (h : ρ.comp η = σ) (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (s : SL(2, k)) :
    toFiniteForm h (algebraicHom σ f s) =
      BialgHom.mapDomain ((ConstantGroup.action ρ).coordinateInl ≫ f).hom
        ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s) := by
  rw [algebraicHom_apply, toFiniteForm_inl, CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

/-- A homomorphism from `SL₂(k)` to the L-group `G(k) ⋊ W` is **algebraic** if it is given by a
homomorphism `SL₂ → G` of affine groups. -/
def IsAlgebraic (θ : SL(2, k) →* LGroup σ k) : Prop :=
  θ ∈ Set.range (algebraicHom σ)

theorem isAlgebraic_iff {θ : SL(2, k) →* LGroup σ k} :
    IsAlgebraic θ ↔ ∃ f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2, algebraicHom σ f = θ :=
  .rfl

@[simp]
theorem isAlgebraic_algebraicHom (f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    IsAlgebraic (algebraicHom σ f) :=
  ⟨f, rfl⟩

/-- The trivial homomorphism is algebraic. -/
@[simp]
theorem isAlgebraic_one : IsAlgebraic (1 : SL(2, k) →* LGroup σ k) :=
  ⟨_, algebraicHom_unitBialgHom_comp_counitBialgHom⟩

namespace IsAlgebraic

variable {θ : SL(2, k) →* LGroup σ k}

/-- An algebraic homomorphism takes values in `G(k)`. -/
theorem right_apply (hθ : IsAlgebraic θ) (s : SL(2, k)) : (θ s).right = 1 := by
  obtain ⟨f, rfl⟩ := hθ
  rw [algebraicHom_apply, right_inl]

/-- An algebraic homomorphism is continuous. -/
theorem continuous [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace W]
    (hθ : IsAlgebraic θ) : Continuous θ := by
  obtain ⟨f, rfl⟩ := hθ
  have h : ⇑(algebraicHom σ f) = fun s ↦ inl (BialgHom.mapDomain f.hom
      ((SpecialLinear.pointsContinuousMulEquiv k k 2).symm s)) := funext fun s ↦ by
    rw [algebraicHom_apply, SpecialLinear.pointsContinuousMulEquiv_symm_apply]
  rw [h]
  exact SemidirectProduct.continuous_inl.comp ((BialgHom.continuous_mapDomain f.hom).comp
    (SpecialLinear.pointsContinuousMulEquiv k k 2).symm.continuous)

/-- The conjugate of an algebraic homomorphism by an element of the L-group is algebraic. -/
theorem conj (hθ : IsAlgebraic θ) (x : LGroup σ k) :
    IsAlgebraic ((MulAut.conj x).toMonoidHom.comp θ) := by
  obtain ⟨f, rfl⟩ := hθ
  refine ⟨x.left • ((σ x.right)⁻¹.asIso.hom ≫ f), MonoidHom.ext fun s ↦ ?_⟩
  -- Conjugation by `x.right` is composition with an automorphism of `G`.
  have h : algebraicHom σ ((σ x.right)⁻¹.asIso.hom ≫ f) s =
      inr x.right * algebraicHom σ f s * (inr x.right)⁻¹ := by
    rw [algebraicHom_apply, algebraicHom_apply, ← map_inv inr, ← inl_aut, pointsAction_apply,
      CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rw [algebraicHom_smul, MonoidHom.comp_apply, h, MonoidHom.comp_apply]
  conv_rhs => rw [← inl_left_mul_inr_right x]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, mul_assoc]

end IsAlgebraic

/-! ### Homomorphisms of L-groups -/

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  {φ : H' ⟶ H} {f : W →* W'} (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/-- The composite of the homomorphism given by `g : SL₂ → G` with the homomorphism of L-groups
induced by an equivariant homomorphism `G → G'` is given by the composite `SL₂ → G → G'`. -/
theorem map_comp_algebraicHom (g : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    (map φ f h k).comp (algebraicHom σ g) = algebraicHom σ' (φ ≫ g) :=
  MonoidHom.ext fun s ↦ by
    simp [algebraicHom_apply, BialgHom.mapDomain_comp, -BialgHom.mapDomain_apply]

/-- Homomorphisms of L-groups preserve algebraic homomorphisms. -/
theorem IsAlgebraic.map {θ : SL(2, k) →* LGroup σ k} (hθ : IsAlgebraic θ) :
    IsAlgebraic ((LGroup.map φ f h k).comp θ) := by
  obtain ⟨g, rfl⟩ := hθ
  exact ⟨φ ≫ g, (map_comp_algebraicHom h g).symm⟩

end Map

/-! ### Results over a field -/

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H}
  {θ : SL(2, k) →* LGroup σ k}

/-- Let `θ` be an algebraic homomorphism from `SL₂(k)` to the L-group, and let `x` commute with its
value at `diag(u, u⁻¹)`. The product of `x` with this value is semisimple exactly when `x` is. -/
theorem IsAlgebraic.isSemisimple_mul_diag2nUnit_iff [Finite σ.range] (hθ : IsAlgebraic θ)
    {x : LGroup σ k} {u : kˣ} (hx : Commute x (θ (diag2nUnit zero_ne_one u))) :
    IsSemisimple (x * θ (diag2nUnit zero_ne_one u)) ↔ IsSemisimple x := by
  obtain ⟨f, rfl⟩ := hθ
  -- In the finite form the value at `diag(u, u⁻¹)` is the value at `u` of a cocharacter.
  have hu : toFiniteForm σ.subtype_comp_rangeRestrict
      (algebraicHom σ f (diag2nUnit zero_ne_one u)) =
      Cocharacter.pointsHom k (((SpecialLinear.simpleCorootCocharacter 1 k 0).comp f.hom).comp
        (ConstantGroup.action σ.range.subtype).coordinateInl.hom) u := by
    rw [algebraicHom_diag2nUnit, toFiniteForm_inl]
    simp [Cocharacter.pointsHom_apply, AlgHom.comp_assoc]
  have h := hx.map (toFiniteForm σ.subtype_comp_rangeRestrict)
  rw [hu] at h
  rw [isSemisimple_def, isSemisimple_def, map_mul, hu]
  exact HopfAlgebra.isSemisimplePoint_mul_pointsHom_iff _ u h

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  {φ : H' ⟶ H} {f : W →* W'}

/-- **Closed immersions detect algebraic homomorphisms.** Let `G` be a closed subgroup of `G'` over
an infinite field. A homomorphism from `SL₂(k)` to `G(k)` is algebraic exactly when it
is algebraic as a homomorphism to the L-group of `G'`. -/
theorem isAlgebraic_map_comp_iff_of_surjective [Infinite k]
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
    (hφ : Function.Surjective φ.hom) (hθ : ∀ s, (θ s).right = 1) :
    IsAlgebraic ((LGroup.map φ f h k).comp θ) ↔ IsAlgebraic θ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hθ ↦ hθ.map h⟩
  have hval (s : SL(2, k)) : BialgHom.mapDomain g.hom
      ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s) =
        BialgHom.mapDomain φ.hom (θ s).left := by
    simpa [algebraicHom_apply, -BialgHom.mapDomain_apply] using
      congrArg SemidirectProduct.left (DFunLike.congr_fun hg s)
  -- Points separate the functions on `SL₂`, so `g` vanishes on the kernel of `φ`.
  have hker : (HopfIdeal.kerOfSurjective φ.hom hφ).toIdeal ≤
      RingHom.ker g.hom.toAlgHom.toRingHom := fun x hx ↦ by
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective] at hx
    rw [RingHom.mem_ker]
    refine SpecialLinear.eq_of_forall_algHom_apply_eq fun p ↦ ?_
    obtain ⟨s, hs⟩ := (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm.surjective
      (WithConv.toConv p)
    have := congrArg (fun q ↦ q.ofConv x) (hval s)
    simp only [hs, BialgHom.mapDomain_apply_apply, hx, map_zero] at this
    simpa using this
  -- So `g` factors through `φ`.
  let g₀ := (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso φ hφ).inv ≫ liftQuotient _ g hker
  have hg₀ : φ ≫ g₀ = g := by
    rw [CommHopfAlgCat.Hom.comp_quotientKerOfSurjectiveIso_inv_assoc,
      CommHopfAlgCat.mkQuotient_comp_liftQuotient]
  refine ⟨g₀, MonoidHom.ext fun s ↦ SemidirectProduct.ext
    (BialgHom.mapDomain_injective_of_surjective φ.hom hφ ?_) (by simp [hθ s])⟩
  rw [← hval s, ← hg₀]
  simp [algebraicHom_apply, BialgHom.mapDomain_comp, -BialgHom.mapDomain_apply]

/-- **Lifting homomorphisms along a closed immersion.** Let `G` be a closed subgroup of `G'`, stable
under `W`, over an infinite field. A continuous homomorphism `ρ` to the L-group of `G'` whose
`G'(k)`-coordinates lie in `G(k)` lifts to a continuous homomorphism `θ` to the L-group of `G`. The
composite of the lift with a homomorphism from `SL₂(k)` is algebraic exactly when that of `ρ` is. -/
theorem exists_continuous_map_comp_eq_of_surjective [Infinite k] [TopologicalSpace k]
    [TopologicalSpace W] {M : Type*} [Monoid M] [TopologicalSpace M]
    {σ' : W →* Aut H'} (h : ∀ w, (σ' w).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
    (hφ : Function.Surjective φ.hom) {ρ : M →* LGroup σ' k} (hρ : Continuous ρ)
    (hmem : ∀ x, (ρ x).left ∈ (BialgHom.mapDomain (A := k) φ.hom).range) :
    ∃ θ : M →* LGroup σ k, (LGroup.map φ (.id W) h k).comp θ = ρ ∧ Continuous θ ∧
      ∀ j : SL(2, k) →* M, IsAlgebraic (θ.comp j) ↔ IsAlgebraic (ρ.comp j) := by
  obtain ⟨θ, rfl⟩ := (exists_map_comp_eq_iff φ (.id W) h k
    (BialgHom.mapDomain_injective_of_surjective φ.hom hφ) Function.injective_id).mpr
      fun x ↦ ⟨hmem x, _, rfl⟩
  refine ⟨θ, rfl, (isEmbedding_map φ (.id W) h k
    (BialgHom.isEmbedding_mapDomain_of_surjective _ hφ) .id).continuous_iff.mpr hρ, fun j ↦ ?_⟩
  rw [MonoidHom.comp_assoc]
  refine ⟨fun hθ ↦ hθ.map (f := .id W) h, fun hθ ↦ ?_⟩
  exact (isAlgebraic_map_comp_iff_of_surjective (f := .id W) h hφ
    fun s ↦ by simpa using hθ.right_apply s).mp hθ

end Field

end TauCeti.Langlands.LGroup
