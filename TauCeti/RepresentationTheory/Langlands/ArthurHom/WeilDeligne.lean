/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Reductive.JacobsonMorozov
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Conjugacy
import TauCeti.Algebra.Lie.Sl2.Equivariant
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.WeilDeligne.Semisimple

/-!
# The Weil–Deligne form of a homomorphism on `W × SL₂`

Let `G` be an affine group over a field `k` of characteristic zero, for example a complex L-group,
and let `ψ : W × SL₂ → G` be a homomorphism that is algebraic on `SL₂`. Such homomorphisms are the
Arthur homomorphisms `TauCeti.Langlands.ArthurHom`; without a boundedness condition on `W` they are
also the homomorphisms underlying Langlands parameters. Let `χ : W → kˣ` be a character. For a Weil
group it is the square root `w ↦ ‖w‖ ^ (1/2)` of the norm. The homomorphism `ψ` gives a pair
`(ρ, N)` of

* the Langlands homomorphism `ρ(w) = ψ(w, diag(χ w, (χ w)⁻¹))`, and
* the nilpotent element `N = dψ(e)` of `Lie(G)`, for the raising matrix `e` of `sl₂`.

They satisfy the Weil–Deligne relation `Ad(ρ(w)) N = (χ w) ^ 2 • N`, that is,
`Ad(ρ(w)) N = ‖w‖ • N` for a Weil group. This file proves that `ψ ↦ (ρ, N)` is a bijection from
conjugacy classes of homomorphisms onto conjugacy classes of pairs in which `N` is nilpotent and
the adjoint action of `W` through `ρ` is semisimple. The second condition holds for Weil–Deligne
parameters that are Frobenius semisimple and have finite inertia image.

Conjugacy is under the rational points of a closed subgroup of `G` with the full Lie algebra. For an
L-group this is the dual group. The group `G` itself need not be connected.

For uniqueness, the neutral elements `h` and `h'` of two homomorphisms with the same pair `(ρ, N)`
are fixed by `Ad ∘ ρ`. By Kostant's theorem a point that commutes with `ρ` and fixes `N` carries `h`
to `h'`, and `ρ`, `N` and the neutral element determine the homomorphism. For existence, the
equivariant Jacobson–Morozov theorem provides an `sl₂` triple `(h, N, f)` with `h` fixed by
`Ad ∘ ρ`. With its cocharacter `μ`, the homomorphism is `w ↦ ρ(w) μ(χ w)⁻¹` on `W`.

## Main results

* `TauCeti.Langlands.ArthurHom.adjointRepresentation_langlandsHom_nilpotent`: the Weil–Deligne
  relation.
* `TauCeti.Langlands.ArthurHom.exists_smul_eq_of_langlandsHom_eq`: homomorphisms with the same pair
  `(ρ, N)` are conjugate.
* `TauCeti.Langlands.ArthurHom.exists_smul_eq_iff_exists_conj_langlandsHom_eq`: homomorphisms are
  conjugate exactly when their pairs are.
* `TauCeti.Langlands.ArthurHom.existsUnique_langlandsHom_eq_of_isSl2Triple`: the homomorphism with
  given `ρ`, `N` and neutral element.
* `TauCeti.Langlands.ArthurHom.exists_langlandsHom_eq_and_forall_exists_smul_eq`: existence, and
  uniqueness up to conjugacy, of the homomorphism with a given pair `(ρ, N)`.
* `TauCeti.GroupWeilDeligneParameter.exists_langlandsHom_eq_and_forall_exists_smul_eq`: the same for
  a Frobenius semisimple Weil–Deligne parameter with values in `G`.

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, Duke Math. J.
  **154** (2010), 431–508, Lemma 2.1 and Proposition 2.2.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032, §3.
-/

public section

open CategoryTheory LieAlgebra TauCeti.Cocharacter WithConv
open scoped MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Langlands.ArthurHom

universe u

section CommRing

variable {W : Type*} [Monoid W] {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k}

/-- The image of `s ∈ SL₂(k)` acts on the image of `sl₂` by conjugation of matrices. -/
theorem adjointRepresentation_sl2Points_differential (ψ : ArthurHom W H) (s : SL(2, k))
    {A B : SpecialLinear.sl (Fin 2) k}
    (h : (s : Matrix (Fin 2) (Fin 2) k) * A.val * (s⁻¹ : SL(2, k)) = B.val) :
    Derivation.adjointRepresentation k H k (ψ.sl2Points s) (ψ.differential A) =
      ψ.differential B := by
  rw [Derivation.adjointRepresentation_apply, sl2Points_apply, differential_apply,
    differential_apply, Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    ← Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, ← derivationComp_adDerivation]
  congr 1
  apply EquivLike.injective (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2)
  apply Subtype.ext
  rw [LieEquiv.apply_symm_apply, SpecialLinear.tangentLieEquivSl_apply,
    SpecialLinear.tangentMatrix_adDerivation_coe, ← SpecialLinear.tangentLieEquivSl_apply,
    LieEquiv.apply_symm_apply, ← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    SpecialLinear.counitPointsMulEquiv_pointInCounitAlgebra, MulEquiv.apply_symm_apply, h]

/-- The cocharacter of an Arthur homomorphism acts on its nilpotent element with weight two. -/
theorem adjointRepresentation_pointsHom_cocharacter_nilpotent (ψ : ArthurHom W H) (u : kˣ) :
    Derivation.adjointRepresentation k H k (pointsHom k ψ.cocharacter u) ψ.nilpotent =
      ((u ^ 2 : kˣ) : k) • ψ.nilpotent := by
  rw [pointsHom_cocharacter, nilpotent_def, ← _root_.map_smul]
  refine ψ.adjointRepresentation_sl2Points_differential _ ?_
  rw [Matrix.SpecialLinearGroup.diag2nUnit_inv, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.SpecialLinearGroup.diag2nUnit_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- The cocharacter of an Arthur homomorphism fixes its neutral element. -/
theorem adjointRepresentation_pointsHom_cocharacter_neutral (ψ : ArthurHom W H) (u : kˣ) :
    Derivation.adjointRepresentation k H k (pointsHom k ψ.cocharacter u) ψ.neutral =
      ψ.neutral := by
  rw [pointsHom_cocharacter, neutral_def]
  refine ψ.adjointRepresentation_sl2Points_differential _ ?_
  rw [Matrix.SpecialLinearGroup.diag2nUnit_inv, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.SpecialLinearGroup.diag2nUnit_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Weil–Deligne relation.** The Langlands homomorphism of an Arthur homomorphism scales its
nilpotent element: `Ad(ψ(w, diag(χ w, (χ w)⁻¹))) N_ψ = (χ w) ^ 2 • N_ψ`. -/
theorem adjointRepresentation_langlandsHom_nilpotent (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    Derivation.adjointRepresentation k H k (ψ.langlandsHom χ w) ψ.nilpotent =
      ((χ w ^ 2 : kˣ) : k) • ψ.nilpotent := by
  rw [langlandsHom_apply, map_mul, mul_apply_eq_comp,
    adjointRepresentation_pointsHom_cocharacter_nilpotent, _root_.map_smul,
    Derivation.adjointRepresentation_apply, ← Derivation.adDerivationLieEquiv_apply,
    adDerivationLieEquiv_weil_nilpotent]

/-- The Langlands homomorphism of an Arthur homomorphism fixes its neutral element. -/
theorem adjointRepresentation_langlandsHom_neutral (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    Derivation.adjointRepresentation k H k (ψ.langlandsHom χ w) ψ.neutral = ψ.neutral := by
  rw [langlandsHom_apply, map_mul, mul_apply_eq_comp,
    adjointRepresentation_pointsHom_cocharacter_neutral,
    Derivation.adjointRepresentation_apply, ← Derivation.adDerivationLieEquiv_apply,
    adDerivationLieEquiv_weil_neutral]

/-- The left-invariant derivation of the nilpotent element is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_nilpotent_eq_zero {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} (ψ : ArthurHom W H) (x : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation ψ.nilpotent)^[n] x = 0 := by
  refine Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent
    (fun N hN ↦ ?_) x
  have : Module.Finite k N := hN
  exact ψ.isNilpotent_comoduleDifferential_nilpotent N

end CommRing

section Field

variable {W : Type*} [Monoid W] {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}

/-- In characteristic zero the neutral element determines the cocharacter. -/
theorem cocharacter_eq_of_neutral_eq {W' : Type*} [Monoid W'] {ψ : ArthurHom W H}
    {ψ' : ArthurHom W' H} (h : ψ.neutral = ψ'.neutral) : ψ.cocharacter = ψ'.cocharacter :=
  BialgHom.eq_of_derivationComp_eq fun d ↦ by
    rw [derivationComp_cocharacter, derivationComp_cocharacter, h]

/-- In characteristic zero, an Arthur homomorphism is determined by its Langlands homomorphism, its
neutral element and its nilpotent element. -/
theorem ext_langlandsHom_neutral_nilpotent {ψ ψ' : ArthurHom W H} (χ : W →* kˣ)
    (hw : ψ.langlandsHom χ = ψ'.langlandsHom χ) (hh : ψ.neutral = ψ'.neutral)
    (he : ψ.nilpotent = ψ'.nilpotent) : ψ = ψ' := by
  refine ext_neutral_nilpotent (MonoidHom.ext fun w ↦ ?_) hh he
  have h := DFunLike.congr_fun hw w
  rwa [langlandsHom_apply, langlandsHom_apply, cocharacter_eq_of_neutral_eq hh,
    mul_left_inj] at h

variable [Algebra.FiniteType k H] {J : HopfIdeal k H} {χ : W →* kˣ}

/-- **Uniqueness up to conjugacy.** Two Arthur homomorphisms with the same Langlands homomorphism
and the same nilpotent element are conjugate. The conjugating point can be taken in any closed
subgroup with the full Lie algebra, such as the dual group in an L-group. -/
theorem exists_smul_eq_of_langlandsHom_eq {ψ ψ' : ArthurHom W H}
    (hw : ψ.langlandsHom χ = ψ'.langlandsHom χ) (he : ψ.nilpotent = ψ'.nilpotent)
    (hJ : J.lieSubalgebra (B := k) = ⊤) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k), g • ψ = ψ' := by
  have : HasUniqueDiv (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    HasUniqueDiv.of_isTorsionFree k _
  have t := ψ.isSl2TripleOrZero
  have t' := ψ'.isSl2TripleOrZero
  rw [← he] at t'
  by_cases h0 : ψ.nilpotent = 0
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_smul]
    exact ext_langlandsHom_neutral_nilpotent χ hw
      ((t.h_eq_zero_of_e_eq_zero h0).trans (t'.h_eq_zero_of_e_eq_zero h0).symm) he
  obtain ⟨g, hg, hcomm, hge, hgh, -⟩ :=
    (t.isSl2Triple (t.e_eq_zero_iff.not.1 h0))
      |>.exists_mem_quotientPointsSubgroup_forall_commute_adjointRepresentation_eq
        (t'.isSl2Triple (t'.e_eq_zero_iff.not.1 h0)) (S := Set.range (ψ.langlandsHom χ))
        (Set.forall_mem_range.2 (ψ.adjointRepresentation_langlandsHom_neutral χ))
        (Set.forall_mem_range.2 (hw ▸ ψ'.adjointRepresentation_langlandsHom_neutral χ)) hJ
  rw [Derivation.adjointRepresentation_apply, ← Derivation.adDerivationLieEquiv_apply] at hge hgh
  refine ⟨g, hg, ext_langlandsHom_neutral_nilpotent χ (MonoidHom.ext fun w ↦ ?_) ?_ ?_⟩
  · rw [langlandsHom_smul_apply, ← (hcomm _ ⟨w, rfl⟩).eq, mul_inv_cancel_right, hw]
  · rw [neutral_smul, hgh]
  · rw [nilpotent_smul, hge, he]

/-- **Arthur homomorphisms and Weil–Deligne pairs have the same conjugacy classes.** Two Arthur
homomorphisms are conjugate under a closed subgroup with the full Lie algebra exactly when the pairs
of their Langlands homomorphisms and nilpotent elements are. -/
theorem exists_smul_eq_iff_exists_conj_langlandsHom_eq {ψ ψ' : ArthurHom W H} (χ : W →* kˣ)
    (hJ : J.lieSubalgebra (B := k) = ⊤) :
    (∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k), g • ψ = ψ') ↔
      ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k k),
        (∀ w, g * ψ.langlandsHom χ w * g⁻¹ = ψ'.langlandsHom χ w) ∧
          Derivation.adjointRepresentation k H k g ψ.nilpotent = ψ'.nilpotent := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, hg, fun w ↦ (langlandsHom_smul_apply g ψ χ w).symm, ?_⟩
    rw [nilpotent_smul, Derivation.adjointRepresentation_apply,
      Derivation.adDerivationLieEquiv_apply]
  · rintro ⟨g, hg, hw, he⟩
    obtain ⟨g', hg', h⟩ := exists_smul_eq_of_langlandsHom_eq (ψ := g • ψ) (ψ' := ψ') (χ := χ)
      (MonoidHom.ext fun w ↦ (langlandsHom_smul_apply g ψ χ w).trans (hw w))
      (by rw [nilpotent_smul, ← he, Derivation.adjointRepresentation_apply,
        Derivation.adDerivationLieEquiv_apply]) hJ
    exact ⟨g' * g, mul_mem hg' hg, by rw [mul_smul, h]⟩

variable {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- The inverse of a value of the cocharacter of an `sl₂` triple `(h, e, f)` fixes `h` and scales
`e` with weight `-2`. -/
private theorem adjointRepresentation_pointsHom_cocharacter_inv (t : IsSl2Triple h e f) (u : kˣ) :
    Derivation.adjointRepresentation k H k (pointsHom k t.cocharacter u)⁻¹ h = h ∧
      Derivation.adjointRepresentation k H k (pointsHom k t.cocharacter u)⁻¹ e =
        (((u ^ 2)⁻¹ : kˣ) : k) • e := by
  let ψ : ArthurHom Unit H := ofSl2Triple 1 t
    (fun w ↦ by rw [Derivation.adDerivationLieEquiv_apply,
      ← Derivation.adjointRepresentation_apply, one_apply, map_one, one_apply_eq_self])
    (fun w ↦ by rw [Derivation.adDerivationLieEquiv_apply,
      ← Derivation.adjointRepresentation_apply, one_apply, map_one, one_apply_eq_self])
  have hc : ψ.cocharacter = t.cocharacter := cocharacter_ofSl2Triple ..
  have hh : ψ.neutral = h := neutral_ofSl2Triple ..
  have he : ψ.nilpotent = e := nilpotent_ofSl2Triple ..
  rw [← map_inv, ← hc, ← hh, ← he, ← inv_pow]
  exact ⟨ψ.adjointRepresentation_pointsHom_cocharacter_neutral _,
    ψ.adjointRepresentation_pointsHom_cocharacter_nilpotent _⟩

variable {ρ : W →* WithConv (H →ₐ[k] k)}

/-- **Existence for a given neutral element.** Let `(h, e, f)` be an `sl₂` triple in `Lie(G)` and
`ρ : W → G(k)` a homomorphism such that `Ad(ρ w)` fixes `h` and multiplies `e` by `(χ w) ^ 2`. Then
there is exactly one Arthur homomorphism with Langlands homomorphism `ρ`, neutral element `h` and
nilpotent element `e`. -/
theorem existsUnique_langlandsHom_eq_of_isSl2Triple (t : IsSl2Triple h e f)
    (hh : ∀ w, Derivation.adjointRepresentation k H k (ρ w) h = h)
    (he : ∀ w, Derivation.adjointRepresentation k H k (ρ w) e = ((χ w ^ 2 : kˣ) : k) • e) :
    ∃! ψ : ArthurHom W H, ψ.langlandsHom χ = ρ ∧ ψ.neutral = h ∧ ψ.nilpotent = e := by
  have hcomm (w : W) (u : kˣ) : Commute (ρ w) (pointsHom k t.cocharacter u) := by
    have h1 : t.cocharacter.conjCocharacter (ρ w) = t.cocharacter :=
      BialgHom.conjCocharacter_eq_self_iff_forall_adjointRepresentation.2 fun d ↦ by
        rw [t.derivationComp_cocharacter, _root_.map_smul, hh]
    have h2 := BialgHom.pointsHom_conjCocharacter (A := k) t.cocharacter (ρ w) u
    rw [h1, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h2
    exact (eq_mul_inv_iff_mul_eq.1 h2).symm
  let φ : W →* WithConv (H →ₐ[k] k) :=
    (ρ.noncommCoprod (pointsHom k t.cocharacter) hcomm).comp ((MonoidHom.id W).prod χ⁻¹)
  have hφ (w : W) : φ w = ρ w * (pointsHom k t.cocharacter (χ w))⁻¹ := by
    simp [φ, MonoidHom.noncommCoprod_apply]
  have hφh (w : W) : Derivation.adDerivationLieEquiv k
      (Derivation.pointInCounitAlgebra k (φ w)) h = h := by
    rw [Derivation.adDerivationLieEquiv_apply, ← Derivation.adjointRepresentation_apply, hφ,
      map_mul, mul_apply_eq_comp, (adjointRepresentation_pointsHom_cocharacter_inv t _).1, hh]
  have hφe (w : W) : Derivation.adDerivationLieEquiv k
      (Derivation.pointInCounitAlgebra k (φ w)) e = e := by
    rw [Derivation.adDerivationLieEquiv_apply, ← Derivation.adjointRepresentation_apply, hφ,
      map_mul, mul_apply_eq_comp, (adjointRepresentation_pointsHom_cocharacter_inv t _).2,
      _root_.map_smul, he, smul_smul, Units.inv_mul, one_smul]
  refine existsUnique_of_exists_of_unique
    ⟨ofSl2Triple φ t hφh hφe, MonoidHom.ext fun w ↦ ?_, neutral_ofSl2Triple ..,
      nilpotent_ofSl2Triple ..⟩ ?_
  · rw [langlandsHom_apply, weil_ofSl2Triple, hφ, cocharacter_ofSl2Triple, inv_mul_cancel_right]
  · rintro ψ ψ' ⟨hw, hh, he⟩ ⟨hw', hh', he'⟩
    exact ext_langlandsHom_neutral_nilpotent χ (hw.trans hw'.symm) (hh.trans hh'.symm)
      (he.trans he'.symm)

end Field

section Group

variable {W : Type*} [Group W] {k : Type u} [Field k] [CharZero k] {χ : W →* kˣ}

/-- **Existence.** Let `N` be zero or the nilpositive element of an `sl₂` triple in `Lie(G)`, and
let `ρ : W → G(k)` be a homomorphism with `Ad(ρ w) N = (χ w) ^ 2 • N`. If the adjoint action of `W`
through `ρ` is semisimple, then `ρ` and `N` are the Langlands homomorphism and the nilpotent element
of an Arthur homomorphism. -/
theorem exists_langlandsHom_eq_of_isSemisimpleRepresentation {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {ρ : W →* WithConv (H →ₐ[k] k)}
    [Representation.IsSemisimpleRepresentation ((Derivation.adjointRepresentation k H k).comp ρ)]
    {N : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hN : N = 0 ∨ ∃ h f, IsSl2Triple h N f)
    (hρ : ∀ w, Derivation.adjointRepresentation k H k (ρ w) N = ((χ w ^ 2 : kˣ) : k) • N) :
    ∃ ψ : ArthurHom W H, ψ.langlandsHom χ = ρ ∧ ψ.nilpotent = N := by
  obtain rfl | ⟨h, f, t⟩ := hN
  · exact ⟨ofWeil ρ, langlandsHom_ofWeil ρ χ, nilpotent_ofWeil ρ⟩
  obtain ⟨h', f', t', hh'⟩ := t.exists_isSl2Triple_forall_apply_h_eq
    ((Derivation.adjointRepresentation k H k).comp ρ) (fun w x y ↦ by
      simp only [MonoidHom.comp_apply, Derivation.adjointRepresentation_apply,
        ← Derivation.adDerivationLieEquiv_apply, LieEquiv.map_lie]) hρ
  obtain ⟨ψ, ⟨hw, -, he⟩, -⟩ := existsUnique_langlandsHom_eq_of_isSl2Triple t' hh' hρ
  exact ⟨ψ, hw, he⟩

/-- **From Weil–Deligne parameters to homomorphisms on `W × SL₂`.** Let `G` be an affine group of
finite type over an algebraically closed field of characteristic zero, and let `J` define a
reductive closed subgroup with the full Lie algebra, such as the dual group in an L-group. Let
`ρ : W → G(k)` be a homomorphism whose adjoint action is semisimple, and let `N` be a nilpotent
element of `Lie(G)`, in the sense that its left-invariant derivation is locally nilpotent, with
`Ad(ρ w) N = (χ w) ^ 2 • N`. Then there is an Arthur homomorphism with Langlands homomorphism `ρ`
and nilpotent element `N`, and it is unique up to conjugation by the points of the subgroup. -/
theorem exists_langlandsHom_eq_and_forall_exists_smul_eq [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {J : HopfIdeal k H}
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hlie : J.lieSubalgebra (B := k) = ⊤) {ρ : W →* WithConv (H →ₐ[k] k)}
    [Representation.IsSemisimpleRepresentation ((Derivation.adjointRepresentation k H k).comp ρ)]
    {N : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hN : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation N)^[n] x = 0)
    (hρ : ∀ w, Derivation.adjointRepresentation k H k (ρ w) N = ((χ w ^ 2 : kˣ) : k) • N) :
    ∃ ψ : ArthurHom W H.obj, (ψ.langlandsHom χ = ρ ∧ ψ.nilpotent = N) ∧
      ∀ ψ' : ArthurHom W H.obj, ψ'.langlandsHom χ = ρ → ψ'.nilpotent = N →
        ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k), g • ψ = ψ' := by
  obtain ⟨ψ, hw, he⟩ := exists_langlandsHom_eq_of_isSemisimpleRepresentation (H := H.obj)
    (HopfIdeal.eq_zero_or_exists_isSl2Triple hJ hlie hN) hρ
  exact ⟨ψ, ⟨hw, he⟩, fun ψ' hw' he' ↦
    exists_smul_eq_of_langlandsHom_eq (hw.trans hw'.symm) (he.trans he'.symm) hlie⟩

/-- **The Weil–Deligne form of a homomorphism on `W × SL₂`.** Let `G` be an affine group of finite
type over an algebraically closed field `k` of characteristic zero, and let `J` define a reductive
closed subgroup with the full Lie algebra, such as the dual group in an L-group. Let `χ` be a
character of `W` with `(χ w) ^ 2 = q ^ deg w`. Every Weil–Deligne parameter `(φ, N)` with values in
`G`, with finite inertia image and Frobenius semisimple adjoint composite, consists of the Langlands
homomorphism and the nilpotent element of an Arthur homomorphism, and the latter is unique up to
conjugation by the points of the subgroup. -/
theorem _root_.TauCeti.GroupWeilDeligneParameter.exists_langlandsHom_eq_and_forall_exists_smul_eq
    [IsAlgClosed k] [TopologicalSpace W] [SeparatelyContinuousMul W]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {J : HopfIdeal k H}
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hlie : J.lieSubalgebra (B := k) = ⊤) {deg : W →* Multiplicative ℤ} {q : ℕ}
    (hχ : ∀ w, ((χ w ^ 2 : kˣ) : k) = (q : k) ^ (deg w).toAdd)
    (D : GroupWeilDeligneParameter k W H deg q) (hI : (D.φ '' (deg.ker : Set W)).Finite)
    (hD : D.adjointComp.IsFrobeniusSemisimple) :
    ∃ ψ : ArthurHom W H.obj, (ψ.langlandsHom χ = D.φ ∧ ψ.nilpotent = D.N) ∧
      ∀ ψ' : ArthurHom W H.obj, ψ'.langlandsHom χ = D.φ → ψ'.nilpotent = D.N →
        ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k), g • ψ = ψ' := by
  have hss := hD.isSemisimpleRepresentation_r
    (GroupWeilDeligneParameter.finite_image_adjointComp_r_ker hI)
  have : Representation.IsSemisimpleRepresentation
      ((Derivation.adjointRepresentation k H k).comp D.φ) := by
    refine (Representation.Equiv.isSemisimpleRepresentation_iff (.mk
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)) fun w ↦
        LinearMap.ext fun x ↦ ?_)).1 hss
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply,
      GroupWeilDeligneParameter.adjointComp_r_apply,
      Derivation.cotangentLinearEquiv_basePointsRepresentation]
  refine ArthurHom.exists_langlandsHom_eq_and_forall_exists_smul_eq hJ hlie D.exists_iterate_N
    fun w ↦ ?_
  rw [Derivation.adjointRepresentation_apply,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, D.adDerivation_N, hχ]

end Group

end TauCeti.Langlands.ArthurHom
