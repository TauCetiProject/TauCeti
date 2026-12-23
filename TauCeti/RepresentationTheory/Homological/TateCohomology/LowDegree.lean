/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# Low-degree Tate cohomology

This file gives the low-degree descriptions used by the Nakayama map. For a representation `M`
of a finite group, degree zero is the quotient of the invariant submodule by the image of the
norm, and degree `-1` is the kernel of the norm modulo the augmentation submodule `I_G M`. For a
trivial representation `A`, the comparison with first group homology identifies degree `-2` with
`Gᵃᵇ ⊗[ℤ] A`, and hence, for the trivial integral representation, with the additive form of the
abelianization. For the trivial representation `R` the same descriptions evaluate degree zero as
`R ⧸ |G|R`, hence as `ZMod |G|` for the trivial integral representation, whose degree `-1` they
make trivial.

For a representation `M` on which multiplication by `|G|` is injective, degree `-1` is the
`|G|`-torsion of the coinvariants `M_G`: the class of `x` in `M_G` is killed by `|G|` exactly when
the norm of `x` is zero. If `M` is torsion-free and `|G|` is regular in `R`, for example for a
lattice over `ℤ`, this is the whole torsion of `M_G`. This is the form of degree `-1` that the
Tate–Nakayama isomorphism for a torus uses, with the cocharacter lattice as `M`.

The degree-zero and degree-`-1` constructions are adapted from
`ClassFieldTheory/Cohomology/TateCohomology.lean` and
`ClassFieldTheory/Cohomology/FiniteCyclic/ExplicitTate.lean` in `kbuzzard/ClassFieldTheory`,
commit `ccc3323c6750abca25b49b35106f54eb3a398509`; the trivial integral calculations are adapted
from `ClassFieldTheory/Cohomology/FiniteCyclic/HerbrandQuotient/Trivial.lean` in the same
repository and commit. The degree-`-2` identification combines Mathlib's comparison with group
homology, `groupHomology.H1AddEquivOfIsTrivial`, and the tensor-product right unitor.

## Main definitions

* `TauCeti.TateCohomology.H0IsoNormQuotient`: `Ĥ⁰(G, M) ≅ Mᴳ / N_G M`.
* `TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient`: `Ĥ⁻¹(G, M) ≅ ker N_G / I_G M`.
* `TauCeti.TateCohomology.HNegOneIsoTorsionBy`: `Ĥ⁻¹(G, M) ≅ M_G[|G|]` when multiplication by
  `|G|` is injective on `M`.
* `TauCeti.TateCohomology.HNegOneIsoTorsion`: `Ĥ⁻¹(G, M) ≅ (M_G)_tors` for a torsion-free `M`
  when `|G|` is regular in `R`.
* `TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial`:
  `Ĥ⁻²(G, A) ≃+ Gᵃᵇ ⊗[ℤ] A` for a trivial representation `A`.
* `TauCeti.TateCohomology.HNegTwoAddEquivAbelianization`:
  `Ĥ⁻²(G, ℤ) ≃+ Additive (Gᵃᵇ)`.
* `TauCeti.TateCohomology.H0LinearEquivTrivial`: for the trivial representation `R`, degree zero
  is `R ⧸ |G|R`.
* `TauCeti.TateCohomology.H0LinearEquivTrivialIntZModCard`: for the trivial integral
  representation, degree zero is `ZMod |G|`.
* `TauCeti.TateCohomology.trivialOne`: the class of `1` in `Ĥ⁰(G, R)` for a `k`-algebra `R` with
  the trivial action.

## Main results

* `Representation.Coinvariants.mk_mem_torsionBy_iff`: if multiplication by `|G|` is injective on
  `V`, the class of `x` in the coinvariants is killed by `|G|` exactly when the norm of `x` is zero.
* `Representation.Coinvariants.torsion_eq_torsionBy`: for a torsion-free `V` and `|G|` regular in
  `k`, the torsion of the coinvariants is their `|G|`-torsion.
* `TauCeti.TateCohomology.natCard_tateCohomology_zero_trivial_int_eq_card`: for trivial integral
  coefficients, degree zero has order the order of the group.
* `TauCeti.TateCohomology.subsingleton_tateCohomology_negOne_trivial_int`: for trivial integral
  coefficients, degree `-1` is trivial.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4.
* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
-/

public noncomputable section

universe u

open CategoryTheory groupCohomology groupHomology LinearMap Rep
open scoped TensorProduct

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The class of the norm of `x` in the coinvariants is `|G|` times the class of `x`. -/
theorem Coinvariants.mk_norm_apply (x : V) :
    Coinvariants.mk ρ (ρ.norm x) = Nat.card G • Coinvariants.mk ρ x := by
  simp [norm, Nat.card_eq_fintype_card]

/-- The norm vanishes on the coinvariant kernel. -/
theorem Coinvariants.ker_le_ker_norm : Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := fun x hx ↦ by
  rw [LinearMap.mem_ker, ← Coinvariants.lift_mk ρ ρ.norm ρ.norm_comp_self,
    (Coinvariants.mk_eq_zero ρ).2 hx, map_zero]

/-- The class of an element of norm zero is killed by `|G|`. -/
theorem Coinvariants.mk_mem_torsionBy_of_norm_eq_zero {x : V} (hx : ρ.norm x = 0) :
    Coinvariants.mk ρ x ∈ Submodule.torsionBy k ρ.Coinvariants (Nat.card G) := by
  rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, ← mk_norm_apply, hx, map_zero]

/-- If multiplication by `|G|` is injective on `V`, the class of `x` in the coinvariants is
killed by `|G|` exactly when the norm of `x` is zero. -/
theorem Coinvariants.mk_mem_torsionBy_iff (hρ : IsSMulRegular V (Nat.card G : k)) (x : V) :
    Coinvariants.mk ρ x ∈ Submodule.torsionBy k ρ.Coinvariants (Nat.card G) ↔ ρ.norm x = 0 := by
  refine ⟨fun h ↦ hρ (?_ : _ • ρ.norm x = _ • 0), mk_mem_torsionBy_of_norm_eq_zero ρ⟩
  rw [Submodule.mem_torsionBy_iff, ← map_smul, mk_eq_zero] at h
  rw [smul_zero, ← map_smul]
  exact ker_le_ker_norm ρ h

omit [Fintype G] in
/-- If `V` is torsion-free and `|G|` is regular in `k`, the torsion of the coinvariants is
their `|G|`-torsion. -/
theorem Coinvariants.torsion_eq_torsionBy [Finite G] [Module.IsTorsionFree k V]
    (hG : IsRegular (Nat.card G : k)) :
    Submodule.torsion k ρ.Coinvariants = Submodule.torsionBy k ρ.Coinvariants (Nat.card G) := by
  refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ⟨⟨_, isRegular_iff_mem_nonZeroDivisors.1 hG⟩, hy⟩)
  obtain ⟨⟨a, ha⟩, hay⟩ := hy
  cases nonempty_fintype G
  induction y using Coinvariants.induction_on with
  | h x =>
  refine mk_mem_torsionBy_of_norm_eq_zero ρ
    ((isRegular_iff_mem_nonZeroDivisors.2 ha).isSMulRegular (?_ : a • ρ.norm x = a • 0))
  rw [Submonoid.mk_smul, ← map_smul, mk_eq_zero] at hay
  rw [smul_zero, ← map_smul]
  exact ker_le_ker_norm ρ hay

end Representation

namespace TauCeti.TateCohomology

section General

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- The norm square shared by the degree-zero and degree `-1` short complexes. -/
private theorem chainsIso₀_hom_comp_norm (M : Rep R G) :
    (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom = M.tateNorm ≫ (cochainsIso₀ M).hom := by
  simp only [Rep.tateNorm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

namespace Zero

variable (M : Rep R G)

/-- The concrete short complex whose homology is degree-zero Tate cohomology. -/
private def shortComplex : ShortComplex (ModuleCat R) :=
  .mk M.norm.asHom.toModuleCatHom (d₀₁ M) (norm_comp_d_eq_zero M)

/-- The degree-zero part of the Tate complex is the norm-to-coboundary short complex. -/
private def isoShortComplex' : (tateComplex M).sc' (-1) 0 1 ≅ shortComplex M :=
  ShortComplex.isoMk (chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M)
    (chainsIso₀_hom_comp_norm M) (comp_d₀₁_eq M)

private def cyclesIso : (tateComplex M).cycles 0 ≅ (shortComplex M).cycles :=
  (tateComplex M).cyclesIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    ShortComplex.cyclesMapIso (isoShortComplex' M)

private theorem cyclesIso_hom_comp_iCycles :
    (cyclesIso M).hom ≫ (shortComplex M).iCycles =
      (tateComplex M).iCycles 0 ≫ (cochainsIso₀ M).hom := by
  simp only [cyclesIso, Iso.trans_hom, Category.assoc, ShortComplex.cyclesMapIso_hom,
    ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  rfl

private def cyclesIsoInvariants :
    (shortComplex M).cycles ≅ ModuleCat.of R M.ρ.invariants :=
  (shortComplex M).moduleCatCyclesIso ≪≫ eqToIso (by rfl) ≪≫
      (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants M)).toModuleIso

private theorem cyclesIsoInvariants_hom_comp_subtype :
    (cyclesIsoInvariants M).hom ≫ ModuleCat.ofHom M.ρ.invariants.subtype =
      (shortComplex M).iCycles := by
  ext
  rfl

private def homologyIso :
    (tateComplex M).homology 0 ≅ (shortComplex M).homology :=
  (tateComplex M).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (isoShortComplex' M)

private def homologyIsoNormQuotient :
    (shortComplex M).homology ≅
      ModuleCat.of R (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) :=
  (shortComplex M).moduleCatHomologyIso ≪≫ eqToIso (by rfl) ≪≫ by
    refine (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants M)) ?_).toModuleIso
    refine Submodule.ext fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, congr(Subtype.val $hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨M.norm.asHom.hom y, norm_comp_d_eq_zero_apply _ y⟩, ⟨_, rfl⟩, rfl⟩

@[reassoc]
private theorem cyclesIso_inv_comp_homologyπ_comp_homologyIso_hom :
    (cyclesIso M).inv ≫ (tateComplex M).homologyπ 0 ≫ (homologyIso M).hom =
      (shortComplex M).homologyπ := by
  simp only [cyclesIso, homologyIso, Iso.trans_inv, Iso.trans_hom, Category.assoc,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc, Iso.inv_hom_id_assoc,
    ShortComplex.homologyMapIso_hom]
  rw [ShortComplex.homologyπ_naturality]
  exact Iso.inv_hom_id_assoc (ShortComplex.cyclesMapIso (isoShortComplex' M)) _

private theorem cyclesIsoInvariants_inv_comp_homologyπ_comp_homologyIsoNormQuotient_hom :
    (cyclesIsoInvariants M).inv ≫ (shortComplex M).homologyπ ≫
        (homologyIsoNormQuotient M).hom =
      ModuleCat.ofHom (Submodule.mkQ
        ((range M.ρ.norm).submoduleOf M.ρ.invariants)) := by
  simp only [cyclesIsoInvariants, homologyIsoNormQuotient, Iso.trans_inv, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc, ShortComplex.moduleCatCyclesIso_inv_π_assoc]
  ext x
  simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Submodule.mkQ_apply]
  simp only [shortComplex, Submodule.Quotient.equiv]
  rfl

end Zero

/-- Degree-zero Tate cohomology is the quotient of the invariant submodule by the image of the
norm. -/
def H0IsoNormQuotient (M : Rep R G) :
    tateCohomology M 0 ≅
      ModuleCat.of R (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) :=
  Zero.homologyIso M ≪≫ Zero.homologyIsoNormQuotient M

/-- The cycles in degree zero of the Tate complex are the invariant submodule. -/
def H0CyclesIso (M : Rep R G) :
    (tateComplex M).cycles 0 ≅ ModuleCat.of R M.ρ.invariants :=
  Zero.cyclesIso M ≪≫
    Zero.cyclesIsoInvariants M

/-- Under the degree-zero identification, including a cycle into the Tate complex is the same as
including the corresponding invariant into the coefficient module. -/
@[reassoc]
theorem H0CyclesIso_hom_comp_subtype (M : Rep R G) :
    (H0CyclesIso M).hom ≫ ModuleCat.ofHom M.ρ.invariants.subtype =
      (tateComplex M).iCycles 0 ≫ (cochainsIso₀ M).hom := by
  simp only [H0CyclesIso, Iso.trans_hom, Category.assoc,
    Zero.cyclesIsoInvariants_hom_comp_subtype]
  exact Zero.cyclesIso_hom_comp_iCycles M

/-- An invariant element, as a cycle of degree `0` of the Tate complex, is the same element as a
`0`-cochain. -/
@[reassoc]
theorem H0CyclesIso_inv_comp_iCycles (M : Rep R G) :
    (H0CyclesIso M).inv ≫ (tateComplex M).iCycles 0 =
      ModuleCat.ofHom M.ρ.invariants.subtype ≫ (cochainsIso₀ M).inv :=
  (Iso.eq_comp_inv (cochainsIso₀ M)).2 ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq _).2 (H0CyclesIso_hom_comp_subtype M).symm))

/-- The map from invariant representatives to degree-zero Tate cohomology. -/
def H0π (M : Rep R G) : ModuleCat.of R M.ρ.invariants ⟶ tateCohomology M 0 :=
  ModuleCat.ofHom (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants)) ≫
    (H0IsoNormQuotient M).inv

/-- The representative map to degree-zero Tate cohomology is the canonical projection from
degree-zero cycles to homology, after identifying those cycles with the invariants. -/
theorem H0π_eq_H0CyclesIso_inv_comp_homologyπ (M : Rep R G) :
    H0π M = (H0CyclesIso M).inv ≫ (tateComplex M).homologyπ 0 := by
  refine (cancel_mono (H0IsoNormQuotient M).hom).1 ?_
  rw [H0π, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine
    (Zero.cyclesIsoInvariants_inv_comp_homologyπ_comp_homologyIsoNormQuotient_hom M).symm.trans ?_
  rw [← Zero.cyclesIso_inv_comp_homologyπ_comp_homologyIso_hom_assoc]
  exact ((Category.assoc _ _ _).trans (congrArg ((Zero.cyclesIsoInvariants M).inv ≫ ·)
    (Category.assoc _ _ _))).symm

/-- Under the degree-zero identification of the cycles with the invariants, `H0π` is the canonical
projection from degree-zero cycles to homology. -/
@[reassoc]
theorem H0CyclesIso_hom_comp_H0π (M : Rep R G) :
    (H0CyclesIso M).hom ≫ H0π M = (tateComplex M).homologyπ 0 := by
  rw [H0π_eq_H0CyclesIso_inv_comp_homologyπ]
  exact Iso.hom_inv_id_assoc _ _

/-- The quotient map from invariant representatives onto degree-zero Tate cohomology is an
epimorphism. -/
instance (M : Rep R G) : Epi (H0π M) :=
  have : Epi (ModuleCat.ofHom (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants))) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  inferInstanceAs <| Epi (_ ≫ _)

/-- Passing an invariant representative to degree-zero Tate cohomology and then applying the
low-degree identification is the quotient map by the norm image. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem H0π_comp_H0IsoNormQuotient_hom (M : Rep R G) :
    H0π M ≫ (H0IsoNormQuotient M).hom =
      ModuleCat.ofHom (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants)) := by
  simp [H0π]

/-- Composing the quotient map by the norm image with the inverse of the low-degree
identification is the map from invariant representatives to degree-zero Tate cohomology. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem mkQ_comp_H0IsoNormQuotient_inv (M : Rep R G) :
    ModuleCat.ofHom (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants)) ≫
      (H0IsoNormQuotient M).inv = H0π M :=
  (Iso.comp_inv_eq _).2 (H0π_comp_H0IsoNormQuotient_hom M).symm

-- `simp` reduces the carrier of `ModuleCat.of R X` to `X` (and `(Rep.trivial ℤ H ℤ).ρ` to
-- `Representation.trivial ℤ H ℤ`) in implicit type arguments before it looks a term up, so the
-- `simp` lemmas evaluating `H0π`, `HNegOneπ` and `H1π` in this file state their left-hand sides
-- through `dsimp% only`, as in #8315.
/-- An invariant represents the zero degree-zero Tate cohomology class exactly when it lies in
the image of the norm. -/
@[simp]
theorem H0π_eq_zero_iff {M : Rep R G} (y : M.ρ.invariants) :
    (dsimp% only (H0π M y)) = 0 ↔ y ∈ (range M.ρ.norm).submoduleOf M.ρ.invariants := by
  rw [← Submodule.Quotient.mk_eq_zero, ← H0π_comp_H0IsoNormQuotient_hom_apply]
  exact ((H0IsoNormQuotient M).toLinearEquiv.map_eq_zero_iff).symm

/-- Two invariants represent the same degree-zero Tate cohomology class exactly when their
difference lies in the image of the norm. -/
@[simp]
theorem H0π_eq_iff {M : Rep R G} (y z : M.ρ.invariants) :
    (dsimp% only (H0π M y = H0π M z)) ↔ y - z ∈ (range M.ρ.norm).submoduleOf M.ρ.invariants := by
  rw [← sub_eq_zero, ← map_sub, H0π_eq_zero_iff]

/-- The invariants have as many elements as the image of the norm times degree zero Tate
cohomology, as `Nat.card`s (which are `0` for infinite types). -/
theorem _root_.Rep.natCard_invariants_eq_natCard_range_norm_mul_natCard_tateCohomology_zero
    (M : Rep R G) :
    Nat.card M.ρ.invariants =
      Nat.card (range M.ρ.norm) * Nat.card (tateCohomology M 0) := by
  have hnorm_le : range M.ρ.norm ≤ M.ρ.invariants := by
    rintro _ ⟨x, rfl⟩
    exact fun a ↦ M.ρ.self_norm_apply a x
  calc
    Nat.card M.ρ.invariants =
        Nat.card ((range M.ρ.norm).submoduleOf M.ρ.invariants) *
          Nat.card (M.ρ.invariants ⧸
            (range M.ρ.norm).submoduleOf M.ρ.invariants) :=
      Submodule.card_eq_card_quotient_mul_card _
    _ = Nat.card (range M.ρ.norm) * Nat.card (tateCohomology M 0) := by
      rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe hnorm_le).toEquiv,
        ← Nat.card_congr (H0IsoNormQuotient M).toLinearEquiv.toEquiv]

/-- Every degree-zero Tate cohomology class is represented by an invariant, so a property of all
classes follows from the property of the classes of invariants. -/
@[elab_as_elim]
theorem H0_induction_on {M : Rep R G} {C : tateCohomology M 0 → Prop} (x : tateCohomology M 0)
    (h : ∀ y : M.ρ.invariants, C (H0π M y)) : C x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (H0π M)).1 inferInstance x
  exact h y

namespace NegOne

variable (M : Rep R G)

/-- The concrete short complex computing degree `-1` Tate cohomology. -/
private def shortComplex : ShortComplex (ModuleCat R) :=
  .mk (d₁₀ M) M.norm.asHom.toModuleCatHom (Rep.comp_eq_zero M)

/-- The degree `-1` part of the Tate complex is the augmentation-to-norm short complex. -/
private def isoShortComplex : (tateComplex M).sc (-1) ≅ shortComplex M :=
  (tateComplex M).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (chainsIso₁ M) (chainsIso₀ M) (cochainsIso₀ M)
      (comp_d₁₀_eq M) (chainsIso₀_hom_comp_norm M)

private def cyclesIso : (tateComplex M).cycles (-1) ≅ (shortComplex M).cycles :=
  ShortComplex.cyclesMapIso (isoShortComplex M)

private theorem cyclesIso_inv_comp_homologyπ_comp_homologyMapIso_hom :
    (cyclesIso M).inv ≫ (tateComplex M).homologyπ (-1) ≫
        (ShortComplex.homologyMapIso (isoShortComplex M)).hom =
      (shortComplex M).homologyπ :=
  (congrArg ((cyclesIso M).inv ≫ ·)
    (ShortComplex.homologyπ_naturality (isoShortComplex M).hom)).trans
    (Iso.inv_hom_id_assoc (ShortComplex.cyclesMapIso (isoShortComplex M)) _)

end NegOne

/-- Degree `-1` Tate cohomology is the kernel of the norm modulo the augmentation submodule,
namely the kernel of the quotient to coinvariants. -/
def HNegOneIsoNormKernelQuotient (M : Rep R G) :
    tateCohomology M (-1) ≅ ModuleCat.of R
      (ker M.ρ.norm ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) := calc
  tateCohomology M (-1) ≅ (NegOne.shortComplex M).homology :=
    ShortComplex.homologyMapIso (NegOne.isoShortComplex M)
  _ ≅ ModuleCat.of R (ker M.ρ.norm ⧸ _) :=
    ShortComplex.moduleCatHomologyIso _
  _ ≅ ModuleCat.of R
      (ker M.ρ.norm ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) := by
    refine (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) ?_).toModuleIso
    rw [← range_d₁₀_eq_coinvariantsKer]
    exact (Submodule.map_id _).trans (LinearMap.range_codRestrict _ _ _)

/-- The quotient map from norm-zero representatives to degree `-1` Tate cohomology. -/
def HNegOneπ (M : Rep R G) : ModuleCat.of R (ker M.ρ.norm) ⟶ tateCohomology M (-1) :=
  ModuleCat.ofHom
      (Submodule.mkQ ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm))) ≫
    (HNegOneIsoNormKernelQuotient M).inv

/-- The quotient map from norm-zero representatives onto degree `-1` Tate cohomology is an
epimorphism. -/
instance (M : Rep R G) : Epi (HNegOneπ M) :=
  have : Epi (ModuleCat.ofHom
      (Submodule.mkQ ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)))) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  inferInstanceAs <| Epi (_ ≫ _)

/-- Under the degree `-1` identification, `HNegOneπ` is the quotient map by the augmentation
submodule. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem HNegOneπ_comp_HNegOneIsoNormKernelQuotient_hom (M : Rep R G) :
    HNegOneπ M ≫ (HNegOneIsoNormKernelQuotient M).hom =
      ModuleCat.ofHom
        (Submodule.mkQ
          ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm))) := by
  simp [HNegOneπ]

-- `dsimp% only` on the left-hand side: see the comment on `H0π_eq_zero_iff`.
/-- A norm-zero element represents zero in degree `-1` Tate cohomology exactly when it belongs to
the augmentation submodule. -/
@[simp]
theorem HNegOneπ_eq_zero_iff {M : Rep R G} (x : ker M.ρ.norm) :
    (dsimp% only (HNegOneπ M x)) = 0 ↔
      x ∈ (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm) := by
  rw [← Submodule.Quotient.mk_eq_zero,
    ← HNegOneπ_comp_HNegOneIsoNormKernelQuotient_hom_apply]
  exact ((HNegOneIsoNormKernelQuotient M).toLinearEquiv.map_eq_zero_iff).symm

/-- Two norm-zero elements represent the same degree `-1` Tate class exactly when their
difference belongs to the augmentation submodule. -/
@[simp]
theorem HNegOneπ_eq_iff {M : Rep R G} (x y : ker M.ρ.norm) :
    (dsimp% only (HNegOneπ M x = HNegOneπ M y)) ↔
      x - y ∈ (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm) := by
  rw [← sub_eq_zero, ← map_sub, HNegOneπ_eq_zero_iff]

/-- The kernel of the norm has as many elements as the kernel of the coinvariants projection
times degree `-1` Tate cohomology, as `Nat.card`s (which are `0` for infinite types). -/
theorem _root_.Rep.natCard_ker_norm_eq_natCard_coinvariantsKer_mul_natCard_tateCohomology_negOne
    (M : Rep R G) :
    Nat.card (ker M.ρ.norm) =
      Nat.card (Representation.Coinvariants.ker M.ρ) *
        Nat.card (tateCohomology M (-1)) := by
  calc
    Nat.card (ker M.ρ.norm) =
        Nat.card ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) *
          Nat.card (ker M.ρ.norm ⧸
            (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) :=
      Submodule.card_eq_card_quotient_mul_card _
    _ = Nat.card (Representation.Coinvariants.ker M.ρ) *
        Nat.card (tateCohomology M (-1)) := by
      rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe (by
        rw [← range_d₁₀_eq_coinvariantsKer]
        exact LinearMap.range_le_ker_iff.mpr
          (ModuleCat.hom_ext_iff.mp (Rep.comp_eq_zero M)))).toEquiv,
        ← Nat.card_congr (HNegOneIsoNormKernelQuotient M).toLinearEquiv.toEquiv]

/-- Every degree `-1` Tate cohomology class is represented by a norm-zero element, so a property
of all classes follows from the property of the classes of norm-zero elements. -/
@[elab_as_elim]
theorem HNegOne_induction_on {M : Rep R G} {C : tateCohomology M (-1) → Prop}
    (x : tateCohomology M (-1)) (h : ∀ y : ker M.ρ.norm, C (HNegOneπ M y)) : C x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (HNegOneπ M)).1 inferInstance x
  exact h y

/-- The cycles in degree `-1` of the Tate complex are the kernel of the norm. -/
def HNegOneCyclesIso (M : Rep R G) :
    (tateComplex M).cycles (-1) ≅ ModuleCat.of R (ker M.ρ.norm) :=
  NegOne.cyclesIso M ≪≫ (NegOne.shortComplex M).moduleCatCyclesIso ≪≫ eqToIso (by rfl)

/-- Under the degree `-1` identification, including a cycle into the Tate complex is the same as
including the corresponding norm-zero element into the coefficient module. -/
@[reassoc]
theorem HNegOneCyclesIso_hom_comp_subtype (M : Rep R G) :
    (HNegOneCyclesIso M).hom ≫ ModuleCat.ofHom (ker M.ρ.norm).subtype =
      (tateComplex M).iCycles (-1) ≫ (chainsIso₀ M).hom := by
  simp only [HNegOneCyclesIso, Iso.trans_hom, Category.assoc]
  exact (congrArg _ (NegOne.shortComplex M).moduleCatCyclesIso_hom_i).trans
    (ShortComplex.cyclesMap_i (NegOne.isoShortComplex M).hom)

/-- A norm-zero element, as a cycle of degree `-1` of the Tate complex, is the same element as a
`0`-chain. -/
@[reassoc]
theorem HNegOneCyclesIso_inv_comp_iCycles (M : Rep R G) :
    (HNegOneCyclesIso M).inv ≫ (tateComplex M).iCycles (-1) =
      ModuleCat.ofHom (ker M.ρ.norm).subtype ≫ (chainsIso₀ M).inv :=
  (Iso.eq_comp_inv (chainsIso₀ M)).2 ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq _).2 (HNegOneCyclesIso_hom_comp_subtype M).symm))

/-- The representative map to degree `-1` Tate cohomology is the canonical projection from
degree `-1` cycles to homology, after identifying those cycles with the kernel of the norm. -/
theorem HNegOneπ_eq_HNegOneCyclesIso_inv_comp_homologyπ (M : Rep R G) :
    HNegOneπ M = (HNegOneCyclesIso M).inv ≫ (tateComplex M).homologyπ (-1) := by
  let S := NegOne.shortComplex M
  let e := ShortComplex.homologyMapIso (NegOne.isoShortComplex M)
  -- The degree `-1` homology of the Tate complex is by definition the homology of its short
  -- complex in degree `-1`; the comparisons are therefore composed as terms, since `rw` cannot
  -- match across that unfolding.
  have h1 : (NegOne.cyclesIso M).inv ≫ (tateComplex M).homologyπ (-1) = S.homologyπ ≫ e.inv :=
    (Iso.eq_comp_inv e).2 ((Category.assoc _ _ _).trans
      (NegOne.cyclesIso_inv_comp_homologyπ_comp_homologyMapIso_hom M))
  have h2 : HNegOneπ M = S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv ≫ e.inv := by
    ext x
    rfl
  refine h2.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ e.inv) S.moduleCatCyclesIso_inv_π.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (S.moduleCatCyclesIso.inv ≫ ·) h1.symm)

/-- A norm-zero element goes to its class in the `|G|`-torsion of the coinvariants. -/
private def kerNormToTorsionBy (M : Rep R G) :
    ker M.ρ.norm →ₗ[R] Submodule.torsionBy R M.ρ.Coinvariants (Nat.card G) :=
  ((Representation.Coinvariants.mk M.ρ).comp (ker M.ρ.norm).subtype).codRestrict _
    fun x ↦ Representation.Coinvariants.mk_mem_torsionBy_of_norm_eq_zero M.ρ x.property

/-- The norm-zero elements with trivial class in the torsion are those in the augmentation
submodule. -/
private theorem ker_kerNormToTorsionBy (M : Rep R G) :
    ker (kerNormToTorsionBy M) =
      (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm) := by
  ext x
  simp [kerNormToTorsionBy, Submodule.submoduleOf, Representation.Coinvariants.mk_eq_zero]

/-- If multiplication by `|G|` is injective on `M`, each `|G|`-torsion class of the coinvariants
is the class of a norm-zero element. -/
private theorem kerNormToTorsionBy_surjective (M : Rep R G)
    (hM : IsSMulRegular M (Nat.card G : R)) :
    Function.Surjective (kerNormToTorsionBy M) := fun y ↦ by
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective M.ρ (y : M.ρ.Coinvariants)
  have hN : M.ρ.norm x = 0 :=
    (Representation.Coinvariants.mk_mem_torsionBy_iff M.ρ hM x).1 (hx ▸ y.property)
  exact ⟨⟨x, hN⟩, Subtype.ext hx⟩

/-- If multiplication by `|G|` is injective on `M`, degree `-1` Tate cohomology is the
`|G|`-torsion of the coinvariants. -/
def HNegOneIsoTorsionBy (M : Rep R G) (hM : IsSMulRegular M (Nat.card G : R)) :
    tateCohomology M (-1) ≅
      ModuleCat.of R (Submodule.torsionBy R M.ρ.Coinvariants (Nat.card G)) :=
  HNegOneIsoNormKernelQuotient M ≪≫
    (Submodule.quotEquivOfEq _ _ (ker_kerNormToTorsionBy M).symm ≪≫ₗ
      (kerNormToTorsionBy M).quotKerEquivOfSurjective
        (kerNormToTorsionBy_surjective M hM)).toModuleIso

/-- `HNegOneIsoTorsionBy` sends the class of a norm-zero element to its class in the
coinvariants. -/
@[simp]
theorem coe_HNegOneIsoTorsionBy_hom_HNegOneπ (M : Rep R G)
    (hM : IsSMulRegular M (Nat.card G : R)) (x : ker M.ρ.norm) :
    ((HNegOneIsoTorsionBy M hM).hom (HNegOneπ M x) : M.ρ.Coinvariants) =
      Representation.Coinvariants.mk M.ρ x := by
  exact congrArg (fun q ↦ ((kerNormToTorsionBy M).quotKerEquivOfSurjective
      (kerNormToTorsionBy_surjective M hM)
      (Submodule.quotEquivOfEq _ _ (ker_kerNormToTorsionBy M).symm q) : M.ρ.Coinvariants))
    (HNegOneπ_comp_HNegOneIsoNormKernelQuotient_hom_apply M x)

/-- If `M` is torsion-free and `|G|` is regular in `R`, degree `-1` Tate cohomology is the
torsion of the coinvariants. -/
def HNegOneIsoTorsion (M : Rep R G) [Module.IsTorsionFree R M]
    (hG : IsRegular (Nat.card G : R)) :
    tateCohomology M (-1) ≅ ModuleCat.of R (Submodule.torsion R M.ρ.Coinvariants) :=
  HNegOneIsoTorsionBy M hG.isSMulRegular ≪≫
    (LinearEquiv.ofEq _ _
      (Representation.Coinvariants.torsion_eq_torsionBy M.ρ hG).symm).toModuleIso

/-- `HNegOneIsoTorsion` sends the class of a norm-zero element to its class in the
coinvariants. -/
@[simp]
theorem coe_HNegOneIsoTorsion_hom_HNegOneπ (M : Rep R G) [Module.IsTorsionFree R M]
    (hG : IsRegular (Nat.card G : R)) (x : ker M.ρ.norm) :
    ((HNegOneIsoTorsion M hG).hom (HNegOneπ M x) : M.ρ.Coinvariants) =
      Representation.Coinvariants.mk M.ρ x := by
  exact coe_HNegOneIsoTorsionBy_hom_HNegOneπ M hG.isSMulRegular x

variable (A : Rep R G) [A.IsTrivial]

/-- For a trivial representation `A`, degree-`-2` Tate cohomology is the tensor product of the
additive abelianization of the group with `A`. -/
def HNegTwoAddEquivTensorOfIsTrivial :
    tateCohomology A (-2) ≃+ (Additive <| Group.Abelianization G) ⊗[ℤ] A :=
  let e : tateCohomology A (-2) ≅ groupHomology.H1 A :=
    (TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).app A
  e.toLinearEquiv.toAddEquiv.trans (H1AddEquivOfIsTrivial A)

/-- The degree `-2` Tate identification factors through the comparison with first homology. -/
theorem HNegTwoAddEquivTensorOfIsTrivial_apply (x : tateCohomology A (-2)) :
    HNegTwoAddEquivTensorOfIsTrivial A x =
      H1AddEquivOfIsTrivial A
        ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app A x) := by
  rw [HNegTwoAddEquivTensorOfIsTrivial]
  rfl

-- `dsimp% only` on the left-hand side: see the comment on `H0π_eq_zero_iff`.
/-- The degree-`-2` identification sends the homology class represented by `(g, a)` to the
elementary tensor `⟦g⟧ ⊗ₜ a`. -/
theorem HNegTwoAddEquivTensorOfIsTrivial_single (g : G) (a : A) :
    (dsimp% only (HNegTwoAddEquivTensorOfIsTrivial A
      ((TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).inv.app A
        (H1π A ((cycles₁IsoOfIsTrivial A).inv (Finsupp.single g a)))))) =
      Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] a :=
  -- The natural isomorphism lands in `groupHomology.functor R G 1`, whereas the low-degree API
  -- uses the definitionally equal alias `groupHomology.H1`; the two facts are therefore composed
  -- as terms, since `rw` cannot match across that unfolding.
  (congrArg (H1AddEquivOfIsTrivial A)
    (((TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).app A).inv_hom_id_apply _)).trans
    (H1AddEquivOfIsTrivial_single A g a)

/-- The inverse degree-`-2` identification sends an elementary tensor to the corresponding Tate
homology class. -/
@[simp]
theorem HNegTwoAddEquivTensorOfIsTrivial_symm_tmul (g : G) (a : A) :
    (HNegTwoAddEquivTensorOfIsTrivial A).symm
        (Additive.ofMul (Group.Abelianization.of g) ⊗ₜ[ℤ] a) =
      (TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).inv.app A
        (H1π A ((cycles₁IsoOfIsTrivial A).inv (Finsupp.single g a))) :=
  (AddEquiv.symm_apply_eq _).2 (HNegTwoAddEquivTensorOfIsTrivial_single (A := A) g a).symm

variable (R G) in
/-- Degree-zero Tate cohomology of the trivial representation `R` is `R ⧸ |G|R`. -/
def H0LinearEquivTrivial :
    tateCohomology (Rep.trivial R G R) 0 ≃ₗ[R] R ⧸ Ideal.span {(Nat.card G : R)} := by
  -- A trivial representation is its own invariant submodule, so the inclusion of the invariants
  -- is an equivalence onto `R`.
  let e : (Rep.trivial R G R).ρ.invariants ≃ₗ[R] R :=
    LinearEquiv.ofTop _ (Representation.invariants_eq_top _)
  have he : (e : (Rep.trivial R G R).ρ.invariants →ₗ[R] R) =
      (Rep.trivial R G R).ρ.invariants.subtype := by
    ext x
    simp [e]
  have hsurjective : Function.Surjective
      ⇑(Rep.trivial R G R).ρ.invariants.subtype :=
    LinearMap.range_eq_top.mp <| by
      rw [Submodule.range_subtype, Representation.invariants_eq_top]
  refine (H0IsoNormQuotient (Rep.trivial R G R)).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ e ?_
  rw [he, Submodule.submoduleOf, Submodule.map_comap_eq_of_surjective hsurjective,
    Representation.range_norm_trivial]

-- `dsimp% only` on the left-hand side: see the comment on `H0π_eq_zero_iff`.
/-- The degree-zero equivalence for the trivial representation sends an invariant representative
to its residue class modulo the order of the group. -/
@[simp]
theorem H0LinearEquivTrivial_H0π (x : (Rep.trivial R G R).ρ.invariants) :
    (dsimp% only (H0LinearEquivTrivial R G (H0π (Rep.trivial R G R) x))) =
      Ideal.Quotient.mk _ (x : R) := by
  simp only [H0LinearEquivTrivial, LinearEquiv.trans_apply]
  rw [Iso.toLinearEquiv_apply, H0π_comp_H0IsoNormQuotient_hom_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

end General

section Abelianization

variable {G : Type} [Group G] [Fintype G]

/-- The degree-`-2` Tate cohomology of the trivial integral representation is the additive
abelianization of the group. -/
def HNegTwoAddEquivAbelianization :
    tateCohomology (Rep.trivial ℤ G ℤ) (-2) ≃+ Additive (Group.Abelianization G) :=
  (HNegTwoAddEquivTensorOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv

/-- The integral degree-`-2` identification is the tensor description followed by the right
unitor. -/
theorem HNegTwoAddEquivAbelianization_apply
    (x : tateCohomology (Rep.trivial ℤ G ℤ) (-2)) :
    HNegTwoAddEquivAbelianization x =
      (TensorProduct.rid ℤ (Additive (Group.Abelianization G)))
        (HNegTwoAddEquivTensorOfIsTrivial (Rep.trivial ℤ G ℤ) x) :=
  (rfl)

-- `dsimp% only` on the left-hand side: see the comment on `H0π_eq_zero_iff`.
/-- The degree-`-2` identification sends the homology class represented by `(g, 1)` to the class
of `g` in the additive abelianization. -/
theorem HNegTwoAddEquivAbelianization_single_one (g : G) :
    (dsimp% only (HNegTwoAddEquivAbelianization
      ((TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).inv.app (Rep.trivial ℤ G ℤ)
        (H1π (Rep.trivial ℤ G ℤ)
          ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv (Finsupp.single g 1)))))) =
      Additive.ofMul (Group.Abelianization.of g) := by
  rw [HNegTwoAddEquivAbelianization, AddEquiv.trans_apply, HNegTwoAddEquivTensorOfIsTrivial_single]
  simp

/-- The inverse integral degree-`-2` identification sends the class of `g` to the Tate homology
class represented by `(g, 1)`. -/
@[simp]
theorem HNegTwoAddEquivAbelianization_symm_of (g : G) :
    HNegTwoAddEquivAbelianization.symm (Additive.ofMul (Group.Abelianization.of g)) =
      (TateCohomology.isoGroupHomology (-2) 1 (Eq.refl (-2))).inv.app
        (Rep.trivial ℤ G ℤ)
        (H1π (Rep.trivial ℤ G ℤ)
          ((cycles₁IsoOfIsTrivial (Rep.trivial ℤ G ℤ)).inv (Finsupp.single g 1))) :=
  (AddEquiv.symm_apply_eq _).2 (HNegTwoAddEquivAbelianization_single_one (G := G) g).symm

end Abelianization

section TrivialOne

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (R : Type u) [Ring R] [Algebra k R]

/-- The class of `1` in degree-zero Tate cohomology `Ĥ⁰(G, R)` of a `k`-algebra `R` with the
trivial action. -/
def trivialOne : tateCohomology (Rep.trivial k G R) 0 :=
  H0π _ ⟨1, fun _ ↦ rfl⟩

/-- `trivialOne` is the degree-zero class of the invariant `1`. -/
theorem trivialOne_def :
    trivialOne (k := k) (G := G) R = H0π (Rep.trivial k G R) ⟨1, fun _ ↦ rfl⟩ :=
  (rfl)

end TrivialOne

section TrivialInt

-- Mathlib's Tate cohomology takes its coefficient ring and its group in a single universe, so
-- with integral coefficients the group is confined to `Type`.
variable (H : Type) [Group H] [Fintype H]

/-- Degree-zero Tate cohomology with trivial integral coefficients is `ZMod |H|`. -/
def H0LinearEquivTrivialIntZModCard :
    tateCohomology (Rep.trivial ℤ H ℤ) 0 ≃ₗ[ℤ] ZMod (Nat.card H) :=
  H0LinearEquivTrivial ℤ H ≪≫ₗ (Int.quotientSpanNatEquivZMod _).toIntLinearEquiv

-- `dsimp% only` on the left-hand side: see the comment on `H0π_eq_zero_iff`.
/-- The degree-zero equivalence sends an invariant representative to its residue class modulo the
order of the group. -/
@[simp]
theorem H0LinearEquivTrivialIntZModCard_H0π (x : (Rep.trivial ℤ H ℤ).ρ.invariants) :
    (dsimp% only (H0LinearEquivTrivialIntZModCard H (H0π (Rep.trivial ℤ H ℤ) x))) = (x : ℤ) := by
  rw [H0LinearEquivTrivialIntZModCard, LinearEquiv.trans_apply, H0LinearEquivTrivial_H0π]
  rfl

/-- The class of `1` corresponds to `1` modulo the order of the group. -/
@[simp]
theorem H0LinearEquivTrivialIntZModCard_trivialOne :
    H0LinearEquivTrivialIntZModCard H (trivialOne (k := ℤ) (G := H) ℤ) = 1 := by
  simpa only [trivialOne_def, Subtype.coe_mk, Int.cast_one] using
    (H0LinearEquivTrivialIntZModCard_H0π H ⟨1, fun _ ↦ rfl⟩)

/-- The order of degree-zero Tate cohomology with trivial integral coefficients is the order of
the group. -/
@[simp]
theorem natCard_tateCohomology_zero_trivial_int_eq_card :
    Nat.card (tateCohomology (Rep.trivial ℤ H ℤ) 0) = Nat.card H := by
  rw [Nat.card_congr (H0LinearEquivTrivialIntZModCard H).toEquiv, Nat.card_zmod]

/-- Degree-zero Tate cohomology with trivial integral coefficients is finite. -/
instance finite_tateCohomology_zero_trivial_int :
    Finite (tateCohomology (Rep.trivial ℤ H ℤ) 0) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_tateCohomology_zero_trivial_int_eq_card]
    exact Nat.card_pos.ne'

/-- Degree `-1` Tate cohomology with trivial integral coefficients is trivial. -/
instance subsingleton_tateCohomology_negOne_trivial_int :
    Subsingleton (tateCohomology (Rep.trivial ℤ H ℤ) (-1)) := by
  have hker : ker (Rep.trivial ℤ H ℤ).ρ.norm = ⊥ := by
    ext x
    simp [Representation.norm]
  have : Subsingleton (ker (Rep.trivial ℤ H ℤ).ρ.norm) := hker ▸ inferInstance
  exact Function.Injective.subsingleton (HNegOneIsoNormKernelQuotient
    (Rep.trivial ℤ H ℤ)).toLinearEquiv.injective

end TrivialInt

end TauCeti.TateCohomology
