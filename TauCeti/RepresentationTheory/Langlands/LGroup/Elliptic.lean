/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.RepresentationTheory.Invariants.Quotient
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.Basic
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Criterion
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Lie
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Invariant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Fixed
import TauCeti.GroupTheory.Index.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible.Elliptic
import TauCeti.RingTheory.LocalRing.Card

/-!
# Elliptic subgroups of the L-group

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k` of
characteristic zero, with an action `σ` of a group `W`, and let `G(k) ⋊ W` be the L-group. Let `Γ`
be a subgroup of the L-group, such as the image of a Langlands parameter. It is **elliptic** if the
elements of `G(k)` that commute with `Γ` are finite modulo those that are central in the L-group.
This is `Subgroup.IsEllipticIn Γ G(k)`, where `G(k)` is the kernel of the projection of the L-group
to `W`. If `Γ` surjects onto `W`, then the group that has to be finite is `S / Z(G)^W`, where `S` is
the centralizer of `Γ` in `G(k)`.

Suppose that `W` acts through a finite quotient. This file proves the following criteria for `Γ` to
be elliptic.

* The L-group fixes each vector of the Lie algebra of `G` that `Γ` fixes.
* If `G` is linearly reductive, for example reductive, and `Γ` surjects onto `W`, then the quotient
  `Ad⁰` of the Lie algebra by the vectors fixed by `G(k)` has no nonzero vector fixed by `Γ`.
* If `G` is linearly reductive and the adjoint action of `Γ` on the Lie algebra is semisimple, then
  `Γ` lies in no proper subgroup of the L-group that is the centralizer of a cocharacter of `G`.
  Classically, for connected reductive `G`, the centralizers that surject onto `W` are the Levi
  subgroups of the L-group, see Borel, §3. This is not formalized here.

If `G` is connected and the adjoint action of `Γ` is semisimple, then an elliptic `Γ` lies in no
proper parabolic subgroup of the L-group.

The group `W` is arbitrary, for example the Weil group of a global field, and it has no topology
here. For the criteria, let `Q` be the image of `W` in the automorphisms of `G`. The map from the
L-group to the rational points of the affine group `G ⋊ Q` is surjective, and it is injective on
`G(k)`. So ellipticity can be tested in `G ⋊ Q`, where the criteria for normal closed subgroups of
affine groups apply. The statement on parabolic subgroups `P` is proved on the Lie algebra of
`P ∩ G(k)`, see `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.eq_bot_of_forall_mem_center`.

## Main results

* `TauCeti.Langlands.LGroup.isEllipticIn_map_iff`: ellipticity does not change along a surjection
  `W → W'` through which the action factors. So it does not depend on the form of the L-group.
* `TauCeti.Langlands.LGroup.isEllipticIn_ker_rightHom_iff_invariants_le`: the criterion on the Lie
  algebra.
* `TauCeti.Langlands.LGroup.isEllipticIn_ker_rightHom_iff_invariants_eq_bot`: the criterion by
  `Ad⁰`.
* `TauCeti.Langlands.LGroup.isEllipticIn_ker_rightHom_iff_forall_centralizer_eq_top`: the criterion
  by centralizers of cocharacters. One direction holds more generally, and is
  `TauCeti.Langlands.LGroup.centralizer_range_pointsHom_eq_top_of_isEllipticIn`.
* `TauCeti.Langlands.LGroup.comap_toFiniteForm_levi`: the centralizer of a cocharacter in the
  L-group is the inverse image of a dynamic Levi subgroup of the affine group `G ⋊ Q`.
* `TauCeti.Langlands.LGroup.IsParabolic.eq_top_of_isEllipticIn`: an elliptic subgroup that acts
  semisimply lies in no proper parabolic subgroup.
* `TauCeti.Langlands.LGroup.isEllipticIn_ker_rightHom_of_isCocomm`: for a torus, or any commutative
  `G`, every subgroup that surjects onto `W` is elliptic.
* `TauCeti.Langlands.LGroup.isEllipticIn_range_iff_isIrreducible_ofGL`: for `GLₙ` with the trivial
  action, a semisimple parameter is elliptic exactly when its `n`-dimensional representation is
  irreducible.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §§1–3.
* [D. Ciubotaru, M. Harris, *On the generalized Ramanujan conjecture over function
  fields*](https://arxiv.org/abs/2311.15300), §5.
* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §3, for parabolic and Levi subgroups of the L-group.
-/

public section

open CategoryTheory SemidirectProduct Subgroup TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u v

section Map

variable {k : Type u} [CommRing k] {H H' : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] {σ : W →* Aut H} {σ' : W' →* Aut H'} {K : Type*} [CommRing K] [Algebra k K]

/-- **Ellipticity does not depend on the form of the L-group.** A surjective homomorphism of
L-groups that is bijective on the points of the affine group preserves ellipticity. For example the
action of `W` can be replaced by the action of a quotient `W'` through which it factors. -/
theorem isEllipticIn_map_iff (φ : H' ⟶ H) (f : W →* W')
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
    (hφ : Function.Bijective (BialgHom.mapDomain φ.hom : WithConv (H →ₐ[k] K) →* _))
    (hf : Function.Surjective f) {Γ : Subgroup (LGroup σ K)} :
    IsEllipticIn (Γ.map (map φ f h K)) (rightHom : LGroup σ' K →* W').ker ↔
      IsEllipticIn Γ (rightHom : LGroup σ K →* W).ker := by
  rw [← map_ker_rightHom φ f h K hφ.surjective]
  exact isEllipticIn_map_iff_of_surjective (map_surjective φ f h K hφ.surjective hf)
    ((disjoint_ker_map_ker_rightHom φ f h K hφ.injective).mono_right (commutator_le_left _ _))

end Map

/-- **Every parameter of a torus is elliptic.** If `G` is commutative, then a subgroup of the
L-group that surjects onto `W` is elliptic, for every action of `W`. -/
theorem isEllipticIn_ker_rightHom_of_isCocomm {k : Type u} [CommRing k]
    {H : _root_.CommHopfAlgCat.{u} k} [Coalgebra.IsCocomm k H] {W : Type*} [Group W]
    {σ : W →* Aut H} {K : Type*} [CommRing K] [Algebra k K] {Γ : Subgroup (LGroup σ K)}
    (hΓ : Γ.map rightHom = ⊤) : IsEllipticIn Γ (rightHom : LGroup σ K →* W).ker := by
  have : IsMulCommutative (rightHom : LGroup σ K →* W).ker := by
    rw [← range_inl_eq_ker_rightHom]
    infer_instance
  exact isEllipticIn_of_sup_eq_top (by rw [← comap_map_eq, hΓ, comap_top])

/-- **An elliptic subgroup lies in no proper centralizer of a cocharacter.** Let `k` be a domain
with infinitely many units, for example an infinite field, and let `W` act on `G` in any way. If an
elliptic subgroup `Γ` of the L-group commutes with the values of a cocharacter of `G`, then these
values are central in the L-group. For the converse see
`TauCeti.Langlands.LGroup.isEllipticIn_ker_rightHom_iff_forall_centralizer_eq_top`. -/
theorem centralizer_range_pointsHom_eq_top_of_isEllipticIn {k : Type u} [CommRing k] [IsDomain k]
    [Infinite kˣ] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W] {σ : W →* Aut H}
    {Γ : Subgroup (LGroup σ k)} (h : IsEllipticIn Γ (rightHom : LGroup σ k →* W).ker)
    {l : H →ₐc[k] LaurentPolynomial k}
    (hΓ : Γ ≤ centralizer ((Cocharacter.pointsHom k l).range.map (inl : _ →* LGroup σ k) :
      Set (LGroup σ k))) :
    centralizer ((Cocharacter.pointsHom k l).range.map (inl : _ →* LGroup σ k) :
      Set (LGroup σ k)) = ⊤ := by
  rw [← MonoidHom.range_comp] at hΓ ⊢
  have hN : ((inl : _ →* LGroup σ k).comp (Cocharacter.pointsHom k l)).range ≤
      (rightHom : LGroup σ k →* W).ker := by
    rintro _ ⟨t, rfl⟩
    exact rightHom_inl _
  have := h.finiteIndex_comap_center (le_centralizer_iff.mp hΓ) hN
  rw [centralizer_eq_top_iff_subset]
  rintro _ ⟨t, rfl⟩
  refine mem_center_iff.mpr fun x ↦ mul_inv_eq_iff_eq_mul.mp ?_
  -- Conjugation by `x` maps `l` to a cocharacter with the same value at infinitely many units.
  have hx (u : kˣ) : x * inl (Cocharacter.pointsHom k l u) * x⁻¹ =
      inl (Cocharacter.pointsHom k (l.comp (conjAut σ x)⁻¹.asIso.hom.hom) u) := by
    rw [mul_inl_mul_inv_eq, pointsAction_apply, Cocharacter.pointsHom_comp]
  have hl : l.comp (conjAut σ x)⁻¹.asIso.hom.hom = l := by
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (FaithfulSMul.algebraMap_injective k k) <|
      (Set.infinite_coe_iff.mp (infinite_of_finiteIndex ((center (LGroup σ k)).comap
        (inl.comp (Cocharacter.pointsHom k l))))).mono fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq, ← inl_inj (φ := pointsAction σ k), ← hx, mul_inv_eq_iff_eq_mul]
    exact mem_center_iff.mp (mem_comap.mp hu) x
  rw [MonoidHom.comp_apply, hx, hl]

section GeneralLinear

variable {k : Type u} [Field k] [IsAlgClosed k] {W : Type*} [Group W] {n : ℕ} [NeZero n]
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} (hσ : σ = 1) {Θ : Type*} [Group Θ]

/-- **For the general linear group, elliptic means irreducible.** Let `W` act trivially on `GLₙ`,
and let `φ` be a homomorphism to the L-group `GLₙ(k) × W` whose `n`-dimensional representation is
semisimple. The image of `φ` is elliptic exactly when this representation is irreducible. -/
theorem isEllipticIn_range_iff_isIrreducible_ofGL (φ : Θ →* LGroup σ k)
    [(Representation.ofGL ((toGeneralLinear hσ).comp φ)).IsSemisimpleRepresentation] :
    IsEllipticIn φ.range (rightHom : LGroup σ k →* W).ker ↔
      (Representation.ofGL ((toGeneralLinear hσ).comp φ)).IsIrreducible := by
  let f : LGroup σ k →* LinearMap.GeneralLinearGroup k (Fin n → k) :=
    Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (toGeneralLinear hσ)
  have hinl (g : LinearMap.GeneralLinearGroup k (Fin n → k)) : ∃ p, f (inl p) = g := by
    obtain ⟨p, hp⟩ := (GeneralLinear.pointsMulEquiv (R := k) n).surjective
      (Matrix.GeneralLinearGroup.toLin.symm g)
    exact ⟨p, by simp [f, hp]⟩
  have hdisj : Disjoint f.ker (rightHom : LGroup σ k →* W).ker := by
    refine Subgroup.disjoint_def.mpr fun {x} hx hx' ↦ ?_
    rw [MonoidHom.mem_ker, rightHom_eq_right] at hx'
    refine ext_toGeneralLinear hσ ?_ (hx'.trans one_right.symm)
    simpa [f, MonoidHom.mem_ker] using hx
  have htop : (rightHom : LGroup σ k →* W).ker.map f = ⊤ := top_unique fun g _ ↦
    let ⟨p, hp⟩ := hinl g
    ⟨inl p, rightHom_inl p, hp⟩
  have hrange : (Representation.ofGL ((toGeneralLinear hσ).comp φ)).asGroupHom.range =
      φ.range.map f := by
    rw [MonoidHom.map_range]
    refine congrArg MonoidHom.range (MonoidHom.ext fun γ ↦ Units.ext ?_)
    rw [Representation.asGroupHom_apply, ← Representation.coeHom_comp_toLin_eq_ofGL]
    simp only [f, MonoidHom.comp_apply, Units.coeHom_apply]
  rw [← Representation.isEllipticIn_range_asGroupHom_iff_isIrreducible, hrange, ← htop]
  exact (isEllipticIn_map_iff_of_surjective (fun g ↦ (hinl g).imp' inl fun _ ↦ id)
    (hdisj.mono_right (commutator_le_left _ _))).symm

end GeneralLinear

section FiniteForm

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} {σ : W →* Aut H}
  (h : ρ.comp η = σ) {K : Type u} [CommRing K] [Algebra k K]

/-- The comparison of the L-group with a finite form `G ⋊ Q` maps `G(K)` onto the points of the
normal factor `G` of `G ⋊ Q`. -/
theorem map_toFiniteForm_ker_rightHom :
    (rightHom : LGroup σ K →* W).ker.map (toFiniteForm h) =
      quotientPointsSubgroup (ConstantGroup.action ρ).coordinateHopfAlgebra
        (HopfIdeal.kerOfSurjective (ConstantGroup.action ρ).coordinateInl.hom
          (ConstantGroup.action ρ).coordinateInl_surjective) (CommAlgCat.of k K) := by
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range, ← range_inl_eq_ker_rightHom,
    MonoidHom.map_range]
  exact congrArg _ (MonoidHom.ext fun g ↦ toFiniteForm_inl h g)

/-- Let `W → Q` be surjective, and let the spectrum of `K` be connected or empty, for example `K` a
field. Then a subgroup of the L-group is elliptic exactly when its image in the points of the finite
form `G ⋊ Q` is elliptic in the points of `G`. -/
theorem isEllipticIn_map_toFiniteForm_iff [PreconnectedSpace (PrimeSpectrum K)]
    (hη : Function.Surjective η) {Γ : Subgroup (LGroup σ K)} :
    IsEllipticIn (Γ.map (toFiniteForm h))
      (quotientPointsSubgroup (ConstantGroup.action ρ).coordinateHopfAlgebra
        (HopfIdeal.kerOfSurjective (ConstantGroup.action ρ).coordinateInl.hom
          (ConstantGroup.action ρ).coordinateInl_surjective) (CommAlgCat.of k K)) ↔
      IsEllipticIn Γ (rightHom : LGroup σ K →* W).ker := by
  rw [← map_toFiniteForm_ker_rightHom h]
  exact isEllipticIn_map_iff_of_surjective (toFiniteForm_surjective h hη)
    ((disjoint_ker_toFiniteForm_ker_rightHom h).mono_right (commutator_le_left _ _))

/-- The comparison with a finite form `G ⋊ Q` intertwines the adjoint representations. -/
theorem adjointRepresentation_toFiniteForm_semidirectLieEquiv
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)] (x : LGroup σ K)
    (z : TensorProduct k K (Module.Dual k (Bialgebra.CotangentSpace k H))) :
    Derivation.adjointRepresentation k (ConstantGroup.action ρ).coordinateHopfAlgebra K
        (toFiniteForm h x) (ConstantGroup.semidirectLieEquiv ρ K z) =
      ConstantGroup.semidirectLieEquiv ρ K (semidirectAdjoint σ K x z) := by
  rw [Derivation.adjointRepresentation_apply,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, toFiniteForm_apply,
    ConstantGroup.adDerivation_semidirectPoint_semidirectLieEquiv,
    semidirectAdjoint_congr (ρ := σ) (ρ' := ρ) (x := x) (x' := ⟨x.left, η x.right⟩) rfl
      (DFunLike.congr_fun h x.right)]

/-- **Dynamic Levi subgroups of `G ⋊ Q` and centralizers in the L-group.** The inverse image in the
L-group of the dynamic Levi subgroup of a finite form `G ⋊ Q` for a cocharacter of `G` is the
centralizer of the values of the cocharacter. The coefficients `K` are a domain with infinitely many
units, for example an infinite field. -/
theorem comap_toFiniteForm_levi [IsDomain K] [Infinite Kˣ] (l : H →ₐc[k] LaurentPolynomial k) :
    (Cocharacter.levi K (l.comp (ConstantGroup.action ρ).coordinateInl.hom)).comap
        (toFiniteForm h) =
      centralizer ((Cocharacter.pointsHom K l).range.map (inl : _ →* LGroup σ K) :
        Set (LGroup σ K)) := by
  have key (x : LGroup σ K) (t : Kˣ) : Commute (toFiniteForm h x)
      (Cocharacter.pointsHom K (l.comp (ConstantGroup.action ρ).coordinateInl.hom) t) ↔
        Commute x (inl (Cocharacter.pointsHom K l t)) := by
    rw [Cocharacter.pointsHom_comp, ← toFiniteForm_inl h, Commute.symm_iff,
      commute_map_iff_of_disjoint (N := (rightHom : LGroup σ K →* W).ker)
        ((disjoint_ker_toFiniteForm_ker_rightHom h).mono_right (commutator_le_left _ _))
        (rightHom_inl _) (mem_top _), Commute.symm_iff]
  ext x
  rw [mem_comap, mem_centralizer_iff]
  constructor
  · rintro hx _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ((key x t).mp (BialgHom.commute_pointsHom_of_mem_levi _ hx t)).eq.symm
  · exact fun hx ↦ BialgHom.mem_levi_of_infinite_commute_pointsHom _ <|
      Set.infinite_univ.mono fun t _ ↦ (key x t).mpr (hx _ ⟨_, ⟨t, rfl⟩, rfl⟩).symm

end FiniteForm

section Field

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {W : Type v} [Group W]
  {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H.obj} {η : W →* Q} {σ : W →* Aut H.obj}
  (h : ρ.comp η = σ)

/-- The affine group `G ⋊ Q`, as an affine group of finite type. -/
private noncomputable abbrev finiteForm (ρ : Q →* Aut H.obj) : FiniteTypeCommHopfAlgCat k :=
  FiniteTypeCommHopfAlgCat.of k (ConstantGroup.action ρ).coordinateHopfAlgebra

/-- The Hopf ideal of the normal factor `G` of `G ⋊ Q`. -/
private noncomputable abbrev normalFactor (ρ : Q →* Aut H.obj) : HopfIdeal k (finiteForm ρ).obj :=
  HopfIdeal.kerOfSurjective (ConstantGroup.action ρ).coordinateInl.hom
    (ConstantGroup.action ρ).coordinateInl_surjective

/-- The adjoint action of a subgroup of the L-group is semisimple exactly when that of its image in
the points of `G ⋊ Q` on the Lie algebra of the normal factor is. -/
private theorem isSemisimpleRepresentation_normalFactor_iff (hI : (normalFactor ρ).IsNormal)
    {Γ : Subgroup (LGroup σ k)} :
    Representation.IsSemisimpleRepresentation
        ((hI.adjointRepresentation k).comp (Γ.map (toFiniteForm h)).subtype) ↔
      Representation.IsSemisimpleRepresentation ((semidirectAdjoint σ k).comp Γ.subtype) := by
  rw [← MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
    ((toFiniteForm h).subgroupMap_surjective Γ)]
  have htop : ((normalFactor ρ).lieSubalgebra (B := k)).toSubmodule = ⊤ := by
    rw [GrpObj.Action.lieSubalgebra_kerOfSurjective_coordinateInl_eq_top,
      LieSubalgebra.top_toSubmodule]
  refine (Representation.Equiv.isSemisimpleRepresentation_iff (.mk
    ((ConstantGroup.semidirectLieEquiv ρ k).toLinearEquiv.trans (LinearEquiv.ofTop _ htop).symm)
    fun γ ↦ ?_)).symm
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LieEquiv.coe_toLinearEquiv, LinearEquiv.coe_ofTop_symm_apply, MonoidHom.comp_apply,
    hI.coe_adjointRepresentation_apply, coe_subtype, MonoidHom.subgroupMap_apply_coe,
    adjointRepresentation_toFiniteForm_semidirectLieEquiv h]

/-- If `G` is linearly reductive, then so is the normal factor of `G ⋊ Q`. -/
private theorem linearlyReductive_normalFactor
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) :
    linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (finiteForm ρ) (normalFactor ρ)).obj :=
  (linearlyReductiveCommHopfAlgProperty k).prop_of_iso
    (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso _
      (ConstantGroup.action ρ).coordinateInl_surjective).symm hH

/-- The cocharacters of `G ⋊ Q` are those of its normal factor `G`. -/
private theorem forall_cocharacter_finiteForm_iff
    {p : ((ConstantGroup.action ρ).coordinateHopfAlgebra →ₐc[k] LaurentPolynomial k) → Prop} :
    (∀ l, (Cocharacter.pointsHom k l).range ≤ quotientPointsSubgroup (finiteForm ρ).obj
        (normalFactor ρ) (CommAlgCat.of k k) → p l) ↔
      ∀ l : H →ₐc[k] LaurentPolynomial k,
        p (l.comp (ConstantGroup.action ρ).coordinateInl.hom) := by
  refine (ConstantGroup.cocharacter_comp_coordinateInl_bijective ρ).surjective.forall.trans
    (forall_congr' fun l ↦ ⟨fun H ↦ H ?_, fun H _ ↦ H⟩)
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
  rintro _ ⟨t, rfl⟩
  exact ⟨Cocharacter.pointsHom k l t, (Cocharacter.pointsHom_comp ..).symm⟩

end Field

section Criteria

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {W : Type v} [Group W]
  {σ : W →* Aut H.obj} {Γ P : Subgroup (LGroup σ k)}

/-- **Subgroups with central invariants lie in no proper parabolic subgroup.** Let `G` be connected,
in characteristic zero. Suppose that a subgroup `Γ` of the L-group acts semisimply on the Lie
algebra of `G` and that the L-group fixes each vector fixed by `Γ`. Then the only parabolic subgroup
of the L-group that contains `Γ` is the whole L-group. Here the action of `W` is arbitrary. If `W`
acts through a finite quotient, the hypothesis on fixed vectors means that `Γ` is elliptic, see
`TauCeti.Langlands.LGroup.IsParabolic.eq_top_of_isEllipticIn`. -/
theorem IsParabolic.eq_top_of_invariants_le [CharZero k] (hP : IsParabolic H P)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (hΓP : Γ ≤ P)
    (hΓ : Representation.IsSemisimpleRepresentation ((semidirectAdjoint σ k).comp Γ.subtype))
    (h : Representation.invariants ((semidirectAdjoint σ k).comp Γ.subtype) ≤
      Representation.invariants (semidirectAdjoint σ k)) : P = ⊤ := by
  have := hP.isAlgClosed
  obtain ⟨I, hI, hIP, hmem, -⟩ := isParabolic_iff.mp hP
  let e := (semidirectAdjointDerivationEquiv k σ).res Γ.subtype
  have he (z) : e z = Derivation.tangentScalarExtensionEquiv z := by
    rw [Representation.Equiv.res_apply, semidirectAdjointDerivationEquiv_apply]
  have := e.isSemisimpleRepresentation_iff.mp hΓ
  have hbot : I = ⊥ := hI.eq_bot_of_forall_mem_center
    (ρ := (semidirectAdjointDerivation k σ).comp Γ.subtype) hH
    (fun γ x hx ↦ by
      rw [MonoidHom.comp_apply, subtype_apply]
      exact semidirectAdjointDerivation_mem_lieSubalgebra ((hmem _).mp (hΓP γ.property)) hx)
    fun x hx _ ↦ by
      obtain ⟨z, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective x
      rw [← he, e.apply_mem_invariants_iff] at hx
      refine (FiniteTypeCommHopfAlgCat.forall_adjointRepresentation_eq_iff_mem_center
        hH).mp fun g ↦ ?_
      rw [← semidirectAdjointDerivation_inl σ,
        semidirectAdjointDerivation_tangentScalarExtensionEquiv,
        (Representation.mem_invariants _ z).mp (h hx) (inl g)]
  rw [← hP.normalizer_eq, hIP, hbot, quotientPointsSubgroup_bot, ← MonoidHom.range_eq_map,
    range_inl_eq_ker_rightHom, normalizer_eq_top]

variable [IsAlgClosed k] [CharZero k] [Finite σ.range]

/-- **Ellipticity on the Lie algebra.** A subgroup `Γ` of the L-group is elliptic exactly when the
L-group fixes each vector of the Lie algebra of `G` that `Γ` fixes. The group `G` need not be
reductive or connected. -/
theorem isEllipticIn_ker_rightHom_iff_invariants_le :
    IsEllipticIn Γ (rightHom : LGroup σ k →* W).ker ↔
      Representation.invariants ((semidirectAdjoint σ k).comp Γ.subtype) ≤
        Representation.invariants (semidirectAdjoint σ k) := by
  have hη := σ.rangeRestrict_surjective
  have hσ := σ.subtype_comp_rangeRestrict
  have key (x : LGroup σ k) (z) :
      Derivation.adjointRepresentation k (finiteForm σ.range.subtype) k (toFiniteForm hσ x)
          (ConstantGroup.semidirectLieEquiv σ.range.subtype k z) =
        ConstantGroup.semidirectLieEquiv σ.range.subtype k z ↔ semidirectAdjoint σ k x z = z := by
    rw [adjointRepresentation_toFiniteForm_semidirectLieEquiv]
    exact EmbeddingLike.apply_eq_iff_eq _
  rw [← isEllipticIn_map_toFiniteForm_iff hσ hη]
  refine (isEllipticIn_quotientPointsSubgroup_iff (H := finiteForm σ.range.subtype)).trans ?_
  rw [GrpObj.Action.lieSubalgebra_kerOfSurjective_coordinateInl_eq_top,
    (ConstantGroup.semidirectLieEquiv σ.range.subtype k).surjective.forall]
  refine forall_congr' fun z ↦ ?_
  simp only [LieSubalgebra.mem_top, true_imp_iff, Representation.mem_invariants, Subtype.forall,
    mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MonoidHom.comp_apply,
    subtype_apply, LieEquiv.coe_toLieHom, (toFiniteForm_surjective (K := k) hσ hη).forall]
  exact imp_congr (forall₂_congr fun x _ ↦ key x z) (forall_congr' fun x ↦ key x z)

/-- **Ellipticity and the adjoint representation modulo the centre.** Let `G` be linearly
reductive, for example reductive. It need not be connected. Let `Γ` be a subgroup of the L-group
that surjects onto `W`. Then `Γ` is elliptic exactly when the quotient `Ad⁰` of the Lie algebra of
`G` by the vectors fixed by `G(k)` has no nonzero vector fixed by `Γ`. For the image of a parameter
`φ` this is `H⁰(φ, Ad⁰) = 0`. -/
theorem isEllipticIn_ker_rightHom_iff_invariants_eq_bot
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) (hΓ : Γ.map rightHom = ⊤) :
    IsEllipticIn Γ (rightHom : LGroup σ k →* W).ker ↔
      Representation.invariants (((semidirectAdjoint σ k).modInvariants
        (rightHom : LGroup σ k →* W).ker).comp Γ.subtype) = ⊥ := by
  have : Representation.IsSemisimpleRepresentation
      ((semidirectAdjoint σ k).comp (rightHom : LGroup σ k →* W).ker.subtype) := by
    have : IsReduced (FiniteTypeCommHopfAlgCat.quotient (finiteForm σ.range.subtype)
      (normalFactor σ.range.subtype)) := HopfAlgebra.isReduced_of_charZero k _
    have hI := (ConstantGroup.action σ.range.subtype).isNormal_kerOfSurjective_coordinateInl
    rw [← isSemisimpleRepresentation_normalFactor_iff σ.subtype_comp_rangeRestrict hI,
      map_toFiniteForm_ker_rightHom]
    exact hI.isSemisimpleRepresentation_adjointRepresentation_comp _
      (linearlyReductive_normalFactor hH)
  rw [isEllipticIn_ker_rightHom_iff_invariants_le,
    Representation.invariants_modInvariants_eq_bot_iff (by rw [← comap_map_eq, hΓ, comap_top])]

/-- **Ellipticity and centralizers of cocharacters.** Let `G` be linearly reductive, for example
reductive. It need not be connected. Let `Γ` be a subgroup of the L-group that acts
semisimply on the Lie algebra of `G`. Then `Γ` is elliptic exactly when it lies in no proper
subgroup of the L-group that is the centralizer of a cocharacter of `G`. -/
theorem isEllipticIn_ker_rightHom_iff_forall_centralizer_eq_top
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj)
    (hΓ : Representation.IsSemisimpleRepresentation ((semidirectAdjoint σ k).comp Γ.subtype)) :
    IsEllipticIn Γ (rightHom : LGroup σ k →* W).ker ↔ ∀ l : H →ₐc[k] LaurentPolynomial k,
      Γ ≤ centralizer ((Cocharacter.pointsHom k l).range.map (inl : _ →* LGroup σ k) :
          Set (LGroup σ k)) →
        centralizer ((Cocharacter.pointsHom k l).range.map (inl : _ →* LGroup σ k) :
          Set (LGroup σ k)) = ⊤ := by
  have hσ := σ.subtype_comp_rangeRestrict
  have hsurj := toFiniteForm_surjective (K := k) hσ σ.rangeRestrict_surjective
  rw [← isEllipticIn_map_toFiniteForm_iff hσ σ.rangeRestrict_surjective]
  refine (isEllipticIn_quotientPointsSubgroup_iff_forall_levi_eq_top
    (H := finiteForm σ.range.subtype) (GrpObj.Action.isNormal_kerOfSurjective_coordinateInl _)
    (linearlyReductive_normalFactor hH)
    ((isSemisimpleRepresentation_normalFactor_iff hσ _).mpr hΓ)).trans ?_
  refine forall_cocharacter_finiteForm_iff.trans (forall_congr' fun l ↦ ?_)
  rw [← comap_toFiniteForm_levi hσ, map_le_iff_le_comap, ← comap_top (toFiniteForm hσ),
    (comap_injective hsurj).eq_iff]

omit [IsAlgClosed k] in
/-- **An elliptic subgroup lies in no proper parabolic subgroup of the L-group.** Let `G` be
connected, and let `Γ` be a subgroup of the L-group that acts semisimply on the Lie algebra of `G`.
If `Γ` is elliptic, then the only parabolic subgroup of the L-group that contains `Γ` is the whole
L-group. -/
theorem IsParabolic.eq_top_of_isEllipticIn (hP : IsParabolic H P)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (hΓP : Γ ≤ P)
    (hΓ : Representation.IsSemisimpleRepresentation ((semidirectAdjoint σ k).comp Γ.subtype))
    (h : IsEllipticIn Γ (rightHom : LGroup σ k →* W).ker) : P = ⊤ :=
  have := hP.isAlgClosed
  hP.eq_top_of_invariants_le hH hΓP hΓ (isEllipticIn_ker_rightHom_iff_invariants_le.mp h)

end Criteria

end TauCeti.Langlands.LGroup
