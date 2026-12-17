/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.RepresentationTheory.SymmetricAlgebra.DividedDifference
import TauCeti.RepresentationTheory.Dual

/-!
# Divided-difference operators of a root pairing

Let `P : RootPairing ι K M N` be a root pairing over a field `K` in which `2 ≠ 0`. The Weyl group
`W` acts on the polynomial functions `S = Sym(M*)` through the contragredient of the weight-space
representation `P.weylGroupRootRep`, and on a linear form `φ` the reflection `sᵢ` in the root `αᵢ`
acts by `sᵢ φ = φ - φ(αᵢ) αᵢ^∨`, where the coroot `αᵢ^∨` is read as the linear form
`P.coroot' i` on `M`. So `f - sᵢ f` is divisible by `αᵢ^∨` for every `f ∈ S`, and the
**divided-difference operator** (Bernstein–Gelfand–Gelfand, Demazure)

`∂ᵢ f = (f - sᵢ f) / αᵢ^∨`

is a well-defined endomorphism of `S`, linear over the invariants `S^W`, which lowers degrees by
one and squares to zero. This file proves that these operators satisfy the braid relations of the
Weyl group: for roots `αᵢ`, `αⱼ` with Cartan entries `⟨αᵢ, αⱼ^∨⟩ = -1` and
`⟨αⱼ, αᵢ^∨⟩ = -k` (`k = 1, 2, 3`) the two alternating products of `∂ᵢ` and `∂ⱼ` of length `3`, `4`,
`6` agree, and the operators of orthogonal roots commute.

For the simple roots of a base `b` of a finite reduced crystallographic root pairing in
characteristic zero these are the braid relations of the Coxeter matrix of `b`. With `∂ᵢ² = 0`,
Matsumoto's theorem then shows that the product `∂_{i₁} ⋯ ∂_{iᵣ}` along a reduced word depends
only on the Weyl group element `w = s_{i₁} ⋯ s_{iᵣ}` it spells, giving an operator `∂_w` of
degree `-ℓ(w)`, and that the product along a word which is not reduced vanishes. So the operators
`∂_w` multiply by the nilCoxeter rule: `∂_v ∂_w = ∂_{vw}` when `ℓ(vw) = ℓ(v) + ℓ(w)`, and `0`
otherwise. These are the operators with which Bernstein, Gelfand and Gelfand and Demazure,
applying them to the product of the positive coroots, obtain a basis of the coinvariant algebra
indexed by the Weyl group, in the degrees given by lengths; that construction is not carried out
here.

## Method

The braid relations are checked in the fraction field `L` of `S`, into which `S` embeds. Write
`σ_w` for the action of `w ∈ W` on `S`. Applying `σ_w` to the defining identity
`αₖ^∨ · ∂ₖ g = g - σ_{sₖ} g` gives, in `L`,

`σ_w (∂ₖ g) = (σ_w g - σ_{w sₖ} g) / σ_w(αₖ^∨)`,

and `σ_{w sₖ} (∂ₖ g) = σ_w (∂ₖ g)` because the image of `∂ₖ` is fixed by `sₖ`. Expanding an
alternating product of `∂ᵢ` and `∂ⱼ` from the outside in with these two rules writes it as an
`L`-linear combination of the translates `σ_w f` over the rank-two subgroup `⟨sᵢ, sⱼ⟩`, the
elements `w` reduced by `sₖ sₖ = 1` and by the braid relation of the group. The denominators
`σ_w(αₖ^∨)` are nonzero and, by `sᵢ αⱼ^∨ = αⱼ^∨ - ⟨αᵢ, αⱼ^∨⟩ αᵢ^∨`, are explicit linear
combinations of `αᵢ^∨` and `αⱼ^∨`; after clearing them the two products agree by `ring`. Only the
two Cartan entries enter, so no rank-two root system is classified.

## Main definitions

* `RootPairing.dividedDifference`: the divided-difference operator `∂ᵢ` of a root, as a linear map
  over the invariants `Sym(M*)^W`.
* `RootPairing.Base.dividedDifference`: the divided-difference operator `∂_w` of a Weyl group
  element relative to a base, the product of the `∂ᵢ` along a reduced word for `w`.

## Main results

* `RootPairing.ι_coroot'_mul_dividedDifference`: the defining identity `αᵢ^∨ · ∂ᵢ f = f - sᵢ f`,
  and `RootPairing.dividedDifference_eq_zero_iff`: `∂ᵢ f = 0` exactly when `sᵢ f = f`.
* `RootPairing.dividedDifference_mul_self`: `∂ᵢ² = 0`.
* `RootPairing.dividedDifference_mem_homogeneousSubmodule`: `∂ᵢ` lowers degrees by one.
* `RootPairing.commute_dividedDifference_of_isOrthogonal`,
  `RootPairing.dividedDifference_braid_three`, `RootPairing.dividedDifference_braid_four` and
  `RootPairing.dividedDifference_braid_six`: the braid relations of types `A₁ × A₁`, `A₂`, `B₂`
  and `G₂`.
* `RootPairing.prod_map_dividedDifference_braidWord`: the braid relations of the Coxeter matrix of
  a base.
* `RootPairing.prod_map_dividedDifference_eq_zero_of_not_isReduced`: the product along a word that
  is not reduced vanishes.
* `RootPairing.Base.dividedDifference_wordProd`: **word independence**, `∂_w` is the product along
  any reduced word for `w`.
* `RootPairing.Base.dividedDifference_mul`: the nilCoxeter multiplication rule.
* `RootPairing.Base.dividedDifference_mem_homogeneousSubmodule`: `∂_w` lowers degrees by `ℓ(w)`.

## References

* I. N. Bernstein, I. M. Gelfand and S. I. Gelfand, *Schubert cells and cohomology of the spaces
  G/P*, Russian Math. Surveys **28** (1973), 1–26.
* M. Demazure, *Invariants symétriques entiers des groupes de Weyl et torsion*, Invent. Math.
  **21** (1973), 287–301.
* H. Hiller, *Geometry of Coxeter Groups*, Research Notes in Mathematics 54, Pitman (1982),
  Chapter IV.

Matsumoto's theorem is `TauCeti.matsumoto`, and the vanishing along words that are not reduced is
`CoxeterSystem.prod_map_eq_zero_of_not_isReduced`.
-/

public section

open Module TauCeti.SymmetricAlgebra

namespace RootPairing

section CommRing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The contragredient action of the reflection in a root on a linear form:
`sᵢ φ = φ - φ(αᵢ) αᵢ^∨`, the coroot `αᵢ^∨` read as the linear form `P.coroot' i` on `M`. -/
theorem weylGroupRootRep_dual_ofIdx_apply (i : ι) (φ : Dual R M) :
    P.weylGroupRootRep.dual (weylGroup.ofIdx P i) φ = φ - φ (P.root i) • P.coroot' i := by
  ext x
  rw [Representation.dual_apply_apply, weylGroup.ofIdx_inv_eq, weylGroupRootRep_ofIdx_apply,
    reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

end CommRing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

section Root

variable [NeZero (2 : K)]

/-- The **divided-difference operator** `∂ᵢ f = (f - sᵢ f) / αᵢ^∨` of the root `αᵢ` on the
polynomial functions `Sym(M*)`, where `sᵢ` is the reflection in `αᵢ` and the coroot `αᵢ^∨` is
read as the linear form `P.coroot' i`. It is linear over the Weyl invariants `Sym(M*)^W`, and it
is characterized by `RootPairing.ι_coroot'_mul_dividedDifference`. -/
noncomputable def dividedDifference (i : ι) :
    SymmetricAlgebra K (Dual K M) →ₗ[P.weylGroupRootRep.dual.symmetricAlgebraInvariants]
      SymmetricAlgebra K (Dual K M) :=
  P.weylGroupRootRep.dual.symmetricAlgebraDividedDifference (weylGroup.ofIdx P i) (P.coroot' i)
    (fun φ ↦ by
      rw [P.weylGroupRootRep_dual_ofIdx_apply, sub_sub_cancel]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (SymmetricAlgebra.isLeftRegular_ι (P.coroot'_ne_zero i))

/-- The defining identity of the divided-difference operator: `αᵢ^∨ · ∂ᵢ f = f - sᵢ f`. -/
@[simp]
theorem ι_coroot'_mul_dividedDifference (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    SymmetricAlgebra.ι K (Dual K M) (P.coroot' i) * P.dividedDifference i f =
      f - P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f := by
  rw [dividedDifference, Representation.symmetricAlgebraDividedDifference_apply,
    Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.ι_mul_dividedDifference f

/-- The divided difference `∂ᵢ f` is the unique `g` with `αᵢ^∨ · g = f - sᵢ f`. -/
theorem dividedDifference_eq_iff {i : ι} {f g : SymmetricAlgebra K (Dual K M)} :
    P.dividedDifference i f = g ↔
      SymmetricAlgebra.ι K (Dual K M) (P.coroot' i) * g =
        f - P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f := by
  rw [dividedDifference, Representation.symmetricAlgebraDividedDifference_apply,
    Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.dividedDifference_eq_iff

/-- The divided difference `∂ᵢ f` vanishes exactly when `f` is fixed by the reflection `sᵢ`. -/
@[simp]
theorem dividedDifference_eq_zero_iff {i : ι} {f : SymmetricAlgebra K (Dual K M)} :
    P.dividedDifference i f = 0 ↔
      P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f = f := by
  rw [dividedDifference_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- The image of `∂ᵢ` is fixed by the reflection `sᵢ`. -/
theorem symmetricAlgebra_ofIdx_dividedDifference (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) (P.dividedDifference i f) =
      P.dividedDifference i f := by
  rw [dividedDifference, Representation.symmetricAlgebraDividedDifference_apply,
    Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.map_dividedDifference_eq
    (fun φ ↦ by rw [← mul_apply_eq_comp, ← map_mul, weylGroup.ofIdx_mul_self, map_one,
      one_apply_eq_self]) f

/-- **The divided-difference operator of a root squares to zero**: `∂ᵢ² = 0`. -/
@[simp]
theorem dividedDifference_mul_self (i : ι) :
    P.dividedDifference i * P.dividedDifference i = 0 :=
  LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, LinearMap.zero_apply, dividedDifference_eq_zero_iff,
      symmetricAlgebra_ofIdx_dividedDifference]

/-- **The divided-difference operator lowers degrees by one**: it sends the polynomial functions of
degree `n + 1` to those of degree `n`. -/
theorem dividedDifference_mem_homogeneousSubmodule (i : ι) {n : ℕ}
    {f : SymmetricAlgebra K (Dual K M)} (hf : f ∈ homogeneousSubmodule K (Dual K M) (n + 1)) :
    P.dividedDifference i f ∈ homogeneousSubmodule K (Dual K M) n := by
  rw [dividedDifference, Representation.symmetricAlgebraDividedDifference_apply]
  exact SymmetricAlgebra.dividedDifference_mem_homogeneousSubmodule hf

/-- **A product of divided-difference operators lowers degrees by its length**: the product of
the `∂ᵢ` along a word `ω` sends the polynomial functions of degree `n + |ω|` to those of
degree `n`. -/
theorem prod_map_dividedDifference_mem_homogeneousSubmodule (ω : List ι) {n : ℕ}
    {f : SymmetricAlgebra K (Dual K M)}
    (hf : f ∈ homogeneousSubmodule K (Dual K M) (n + ω.length)) :
    (ω.map P.dividedDifference).prod f ∈ homogeneousSubmodule K (Dual K M) n := by
  induction ω generalizing n with
  | nil => simpa using hf
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact P.dividedDifference_mem_homogeneousSubmodule i
      (ih (by rwa [List.length_cons, add_comm ω.length 1, ← add_assoc] at hf))

/-! ### Expansion in the fraction field -/

/-- The images in the fraction field of the transported coroots `σ_w(αₖ^∨)` are nonzero. -/
private lemma algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero (w : P.weylGroup) (k : ι) :
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
      (P.weylGroupRootRep.dual.symmetricAlgebraAut w
        (SymmetricAlgebra.ι K (Dual K M) (P.coroot' k))) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (P.weylGroupRootRep.dual.symmetricAlgebraAut w).injective,
    map_eq_zero_iff _ (SymmetricAlgebra.ι_injective K _)]
  exact P.coroot'_ne_zero k

/-- The defining identity transported by `σ_w` and read in the fraction field:
`σ_w (∂ₖ g) = (σ_w g - σ_{w sₖ} g) / σ_w(αₖ^∨)`. -/
private lemma algebraMap_symmetricAlgebraAut_dividedDifference (w : P.weylGroup) (k : ι)
    (g : SymmetricAlgebra K (Dual K M)) :
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut w (P.dividedDifference k g)) =
      (algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
          (P.weylGroupRootRep.dual.symmetricAlgebraAut w g) -
        algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
          (P.weylGroupRootRep.dual.symmetricAlgebraAut (w * weylGroup.ofIdx P k) g)) /
        algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
          (P.weylGroupRootRep.dual.symmetricAlgebraAut w
            (SymmetricAlgebra.ι K (Dual K M) (P.coroot' k))) := by
  have h := P.ι_coroot'_mul_dividedDifference k g
  rw [← Representation.toLinearMap_symmetricAlgebraAut, AlgEquiv.toLinearMap_apply] at h
  rw [eq_div_iff (P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero w k), mul_comm, ← map_mul,
    ← map_mul, h, map_sub, map_sub, map_mul, AlgEquiv.mul_apply]

/-- The image of `∂ₖ` is fixed by `sₖ`, in the form `σ_{w sₖ} (∂ₖ g) = σ_w (∂ₖ g)`. -/
private lemma symmetricAlgebraAut_mul_ofIdx_dividedDifference (w : P.weylGroup) (k : ι)
    (g : SymmetricAlgebra K (Dual K M)) :
    P.weylGroupRootRep.dual.symmetricAlgebraAut (w * weylGroup.ofIdx P k)
        (P.dividedDifference k g) =
      P.weylGroupRootRep.dual.symmetricAlgebraAut w (P.dividedDifference k g) := by
  rw [map_mul, AlgEquiv.mul_apply,
    Representation.symmetricAlgebraAut_apply _ (weylGroup.ofIdx P k),
    ← Representation.symmetricAlgebra_apply, symmetricAlgebra_ofIdx_dividedDifference]

omit [NeZero (2 : K)] in
/-- To prove an identity of operators on `Sym(M*)`, it suffices to compare the images of their
values under `σ_1` in the fraction field, which is the form the expansion lemmas above rewrite. -/
private lemma ext_algebraMap_symmetricAlgebraAut_one
    {F G : Module.End P.weylGroupRootRep.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra K (Dual K M))}
    (h : ∀ f, algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut 1 (F f)) =
      algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut 1 (G f))) :
    F = G :=
  LinearMap.ext fun f ↦ (P.weylGroupRootRep.dual.symmetricAlgebraAut 1).injective
    (IsFractionRing.injective _ _ (h f))

omit [NeZero (2 : K)] in
/-- The transported coroots satisfy `σ_{w sₘ}(αₖ^∨) = σ_w(αₖ^∨) - ⟨αₘ, αₖ^∨⟩ σ_w(αₘ^∨)`. -/
private lemma algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot' (w : P.weylGroup) (m k : ι) :
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut (w * weylGroup.ofIdx P m)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' k))) =
      algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
          (P.weylGroupRootRep.dual.symmetricAlgebraAut w
            (SymmetricAlgebra.ι K (Dual K M) (P.coroot' k))) -
        algebraMap K (FractionRing (SymmetricAlgebra K (Dual K M))) (P.pairing m k) *
          algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
            (P.weylGroupRootRep.dual.symmetricAlgebraAut w
              (SymmetricAlgebra.ι K (Dual K M) (P.coroot' m))) := by
  simp only [map_mul, AlgEquiv.mul_apply, Representation.symmetricAlgebraAut_ι,
    weylGroupRootRep_dual_ofIdx_apply, root_coroot'_eq_pairing, map_sub, map_smul,
    AlgEquiv.commutes, Algebra.smul_def, IsScalarTower.algebraMap_apply K
      (SymmetricAlgebra K (Dual K M)) (FractionRing (SymmetricAlgebra K (Dual K M)))]

omit [NeZero (2 : K)] in
/-- The transported coroots `σ_w(αₖ^∨)` met in expanding the two alternating products of length
six in type `G₂`, as combinations of `A = αᵢ^∨` and `B = αⱼ^∨`: they are the six positive
coroots `A`, `B`, `A + B`, `A + 2B`, `A + 3B`, `2A + 3B` of the rank-two subsystem, each met
twice. -/
private lemma algebraMap_symmetricAlgebraAut_ι_coroot'_G2 {i j : ι} (hij : P.pairing i j = -1)
    (hji : P.pairing j i = -3) {A B : FractionRing (SymmetricAlgebra K (Dual K M))}
    (hA : algebraMap _ _ (P.weylGroupRootRep.dual.symmetricAlgebraAut 1
      (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A)
    (hB : algebraMap _ _ (P.weylGroupRootRep.dual.symmetricAlgebraAut 1
      (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = B) :
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut (1 * weylGroup.ofIdx P i)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = A + B ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut (1 * weylGroup.ofIdx P j)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A + B * 3 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut (1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A * 2 + B * 3 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut (1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = A + B * 2 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = A + B * 2 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A * 2 + B * 3 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i *
            weylGroup.ofIdx P j)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A + B * 3 ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j *
            weylGroup.ofIdx P i)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = A + B ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i *
            weylGroup.ofIdx P j * weylGroup.ofIdx P i)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = B ∧
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
        (P.weylGroupRootRep.dual.symmetricAlgebraAut
          (1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j *
            weylGroup.ofIdx P i * weylGroup.ofIdx P j)
          (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot', pairing_same, hij, hji, hA, hB]
    simp only [map_neg, map_one, map_ofNat]
    ring

/-! ### The braid relations -/

variable {i j : ι}

/-- **The divided-difference operators of orthogonal roots commute.** -/
theorem commute_dividedDifference_of_isOrthogonal (h : P.IsOrthogonal i j) :
    Commute (P.dividedDifference i) (P.dividedDifference j) := by
  have hg : 1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
    rw [one_mul, one_mul]
    exact (weylGroup.commute_ofIdx_of_isOrthogonal P h).eq.symm
  obtain ⟨hij, hji⟩ := h
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference, hg]
  field_simp (disch := exact P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero _ _)
  -- Write the transported coroots in terms of `αᵢ^∨` and `αⱼ^∨`.
  simp only [Representation.symmetricAlgebraAut_ι, map_mul, AlgEquiv.mul_apply, map_one,
    one_mul, AlgEquiv.one_apply, weylGroupRootRep_dual_ofIdx_apply, root_coroot'_eq_pairing,
    map_sub, map_smul, hij, hji, Algebra.smul_def]
  simp only [map_zero]
  ring

/-- **The braid relation of length three** for the divided-difference operators of two roots with
Cartan entries `-1` and `-1`, the `A₂` configuration: `∂ᵢ ∂ⱼ ∂ᵢ = ∂ⱼ ∂ᵢ ∂ⱼ`. -/
theorem dividedDifference_braid_three (hij : P.pairing i j = -1) (hji : P.pairing j i = -1) :
    P.dividedDifference i * P.dividedDifference j * P.dividedDifference i =
      P.dividedDifference j * P.dividedDifference i * P.dividedDifference j := by
  have hg : 1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j =
      1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i := by
    rw [one_mul, one_mul, ← mul_inv_eq_one]
    simpa [mul_assoc, pow_succ] using
      weylGroup.pow_three_ofIdx_mul_ofIdx_eq_one P j i (by rw [hij, hji]; norm_num)
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference,
    symmetricAlgebraAut_mul_ofIdx_dividedDifference, hg]
  field_simp (disch := exact P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero _ _)
  -- Write the transported coroots in terms of `αᵢ^∨` and `αⱼ^∨`.
  simp only [Representation.symmetricAlgebraAut_ι, map_mul, AlgEquiv.mul_apply, map_one,
    one_mul, AlgEquiv.one_apply, weylGroupRootRep_dual_ofIdx_apply, root_coroot'_eq_pairing,
    map_sub, map_smul, pairing_same, hij, hji, Algebra.smul_def]
  simp only [map_neg, map_one, map_ofNat]
  ring

/-- **The braid relation of length four** for the divided-difference operators of two roots with
Cartan entries `⟨αᵢ, αⱼ^∨⟩ = -1` and `⟨αⱼ, αᵢ^∨⟩ = -2`, the `B₂` configuration:
`∂ᵢ ∂ⱼ ∂ᵢ ∂ⱼ = ∂ⱼ ∂ᵢ ∂ⱼ ∂ᵢ`. -/
theorem dividedDifference_braid_four (hij : P.pairing i j = -1) (hji : P.pairing j i = -2) :
    P.dividedDifference i * P.dividedDifference j * P.dividedDifference i * P.dividedDifference j =
      P.dividedDifference j * P.dividedDifference i * P.dividedDifference j *
        P.dividedDifference i := by
  have hg : 1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j *
      weylGroup.ofIdx P i =
      1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i *
        weylGroup.ofIdx P j := by
    rw [one_mul, one_mul, ← mul_inv_eq_one]
    simpa [mul_assoc, pow_succ] using
      weylGroup.pow_four_ofIdx_mul_ofIdx_eq_one P j i (by rw [hij, hji]; norm_num)
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference,
    symmetricAlgebraAut_mul_ofIdx_dividedDifference, hg]
  field_simp (disch := exact P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero _ _)
  -- Write the transported coroots in terms of `αᵢ^∨` and `αⱼ^∨`.
  simp only [Representation.symmetricAlgebraAut_ι, map_mul, AlgEquiv.mul_apply, map_one,
    one_mul, AlgEquiv.one_apply, weylGroupRootRep_dual_ofIdx_apply, root_coroot'_eq_pairing,
    map_sub, map_smul, pairing_same, hij, hji, Algebra.smul_def]
  simp only [map_neg, map_one, map_ofNat]
  ring

/-- **The braid relation of length six** for the divided-difference operators of two roots with
Cartan entries `⟨αᵢ, αⱼ^∨⟩ = -1` and `⟨αⱼ, αᵢ^∨⟩ = -3`, the `G₂` configuration:
`(∂ᵢ ∂ⱼ)³ = (∂ⱼ ∂ᵢ)³`. -/
theorem dividedDifference_braid_six (hij : P.pairing i j = -1) (hji : P.pairing j i = -3) :
    P.dividedDifference i * P.dividedDifference j * P.dividedDifference i * P.dividedDifference j *
        P.dividedDifference i * P.dividedDifference j =
      P.dividedDifference j * P.dividedDifference i * P.dividedDifference j *
        P.dividedDifference i * P.dividedDifference j * P.dividedDifference i := by
  have hg : 1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j *
      weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i *
        weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
    rw [one_mul, one_mul, ← mul_inv_eq_one]
    simpa [mul_assoc, pow_succ] using
      weylGroup.pow_six_ofIdx_mul_ofIdx_eq_one P j i (by rw [hij, hji]; norm_num)
  obtain ⟨A, hA⟩ : ∃ A, algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
      (P.weylGroupRootRep.dual.symmetricAlgebraAut 1
        (SymmetricAlgebra.ι K (Dual K M) (P.coroot' i))) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
      (P.weylGroupRootRep.dual.symmetricAlgebraAut 1
        (SymmetricAlgebra.ι K (Dual K M) (P.coroot' j))) = B := ⟨_, rfl⟩
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ :=
    P.algebraMap_symmetricAlgebraAut_ι_coroot'_G2 hij hji hA hB
  -- The six positive coroots are nonzero.
  have h0 := P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero
  have dA : A ≠ 0 := hA ▸ h0 1 i
  have dB : B ≠ 0 := hB ▸ h0 1 j
  have d₀ : A + B ≠ 0 := e₀ ▸ h0 _ _
  have d₁ : A + B * 3 ≠ 0 := e₁ ▸ h0 _ _
  have d₂ : A * 2 + B * 3 ≠ 0 := e₂ ▸ h0 _ _
  have d₃ : A + B * 2 ≠ 0 := e₃ ▸ h0 _ _
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`, and
  -- write the transported coroots as the positive coroots above, before clearing denominators:
  -- with the denominators in this common form, the identity is small enough for `ring`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference,
    symmetricAlgebraAut_mul_ofIdx_dividedDifference, hg]
  rw [hA, hB, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]
  field_simp
  ring

end Root

/-! ### The braid relations of a base -/

section Base

variable [Finite ι] [CharZero K] [P.IsCrystallographic] (b : P.Base)

/-- **The divided-difference operators of the simple roots of a base satisfy the braid relations
of its Coxeter matrix**: for simple roots `αₖ`, `αₗ` with Coxeter entry `m`, the two alternating
products of `∂ₖ` and `∂ₗ` of length `m` agree. -/
theorem prod_map_dividedDifference_braidWord (k l : b.support) :
    ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase P b) k l).map
        fun m : b.support ↦ P.dividedDifference m).prod =
      ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase P b) l k).map
        fun m : b.support ↦ P.dividedDifference m).prod := by
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have hc (k l : b.support) : (b.cartanMatrix k l : K) = P.pairing k l := by
    simpa using b.algebraMap_cartanMatrixIn_apply ℤ k l
  have hmem := TauCeti.cartanMatrix_mul_cartanMatrix_mem_of_ne P b hkl
  have hsymm := b.cartanMatrix_apply_eq_zero_iff_symm (i := k) (j := l)
  have hkl' := b.cartanMatrix_mem_of_ne hkl
  have hlk' := b.cartanMatrix_mem_of_ne hkl.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem hkl' hlk'
  -- The two Cartan entries form one of the four rank-two configurations, in either order.
  have key : b.cartanMatrix k l = 0 ∧ b.cartanMatrix l k = 0 ∨
      b.cartanMatrix k l = -1 ∧ b.cartanMatrix l k = -1 ∨
      b.cartanMatrix k l = -1 ∧ b.cartanMatrix l k = -2 ∨
      b.cartanMatrix k l = -2 ∧ b.cartanMatrix l k = -1 ∨
      b.cartanMatrix k l = -1 ∧ b.cartanMatrix l k = -3 ∨
      b.cartanMatrix k l = -3 ∧ b.cartanMatrix l k = -1 := by
    rcases hkl' with h₁ | h₁ | h₁ | h₁ <;> rcases hlk' with h₂ | h₂ | h₂ | h₂ <;> simp_all
  simp only [CoxeterSystem.braidWord, TauCeti.coxeterMatrixOfBase_apply]
  rcases key with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    have p₁ := hc k l <;> have p₂ := hc l k <;> simp only [h₁, h₂] at p₁ p₂ ⊢ <;>
    norm_num [CoxeterSystem.alternatingWord, ← mul_assoc, TauCeti.coxeterOrder_zero,
      TauCeti.coxeterOrder_one, TauCeti.coxeterOrder_two, TauCeti.coxeterOrder_three] at p₁ p₂ ⊢
  · exact (P.commute_dividedDifference_of_isOrthogonal ⟨p₁.symm, p₂.symm⟩).eq
  · exact (P.dividedDifference_braid_three p₁.symm p₂.symm).symm
  · exact P.dividedDifference_braid_four p₁.symm p₂.symm
  · exact (P.dividedDifference_braid_four p₂.symm p₁.symm).symm
  · exact P.dividedDifference_braid_six p₁.symm p₂.symm
  · exact (P.dividedDifference_braid_six p₂.symm p₁.symm).symm

variable [P.IsReduced]

/-- **The product of the divided-difference operators along a word that is not reduced vanishes.**
Here a word in the simple roots of a base is reduced for the Coxeter system of the Weyl group. -/
theorem prod_map_dividedDifference_eq_zero_of_not_isReduced {ω : List b.support}
    (hω : ¬(TauCeti.weylCoxeterSystem P b).IsReduced ω) :
    (ω.map fun m : b.support ↦ P.dividedDifference m).prod = 0 :=
  (TauCeti.weylCoxeterSystem P b).prod_map_eq_zero_of_not_isReduced _
    (fun m ↦ P.dividedDifference_mul_self m) (P.prod_map_dividedDifference_braidWord b) hω

variable {P}

/-- The **divided-difference operator `∂_w` of a Weyl group element** relative to a base: the
product `∂_{i₁} ⋯ ∂_{iᵣ}` of the divided-difference operators of the simple roots along a reduced
word `w = s_{i₁} ⋯ s_{iᵣ}`. By `RootPairing.Base.dividedDifference_wordProd` it does not depend on
the reduced word. -/
noncomputable def Base.dividedDifference (w : P.weylGroup) :
    Module.End P.weylGroupRootRep.dual.symmetricAlgebraInvariants
      (SymmetricAlgebra K (Dual K M)) :=
  (((TauCeti.weylCoxeterSystem P b).reducedWord w).map
    fun m : b.support ↦ P.dividedDifference m).prod

/-- **Word independence of the divided-difference operators**: the product `∂_{i₁} ⋯ ∂_{iᵣ}` along
any reduced word for `w` is `∂_w`. -/
theorem Base.dividedDifference_wordProd {ω : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω) :
    b.dividedDifference ((TauCeti.weylCoxeterSystem P b).wordProd ω) =
      (ω.map fun m : b.support ↦ P.dividedDifference m).prod :=
  TauCeti.matsumoto (TauCeti.weylCoxeterSystem P b) _ (P.prod_map_dividedDifference_braidWord b)
    ((TauCeti.weylCoxeterSystem P b).isReduced_reducedWord _) hω
    ((TauCeti.weylCoxeterSystem P b).wordProd_reducedWord _)

/-- The divided-difference operator of the identity is the identity. -/
@[simp]
theorem Base.dividedDifference_one : b.dividedDifference 1 = 1 := by
  simpa using b.dividedDifference_wordProd (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- The divided-difference operator of a simple reflection is that of its simple root. -/
@[simp]
theorem Base.dividedDifference_ofIdx (i : b.support) :
    b.dividedDifference (weylGroup.ofIdx P i) = P.dividedDifference i := by
  simpa using b.dividedDifference_wordProd (ω := [i])
    (by simp [CoxeterSystem.IsReduced])

/-- **The nilCoxeter multiplication rule**: `∂_v ∂_w = ∂_{vw}` when lengths add,
`ℓ(vw) = ℓ(v) + ℓ(w)`, and `∂_v ∂_w = 0` otherwise. -/
theorem Base.dividedDifference_mul (v w : P.weylGroup) :
    b.dividedDifference v * b.dividedDifference w =
      if (TauCeti.weylCoxeterSystem P b).length (v * w) =
          (TauCeti.weylCoxeterSystem P b).length v + (TauCeti.weylCoxeterSystem P b).length w then
        b.dividedDifference (v * w) else 0 := by
  classical
  exact (TauCeti.weylCoxeterSystem P b).mul_eq_ite_of_reducedWordLift _
    (fun m ↦ P.dividedDifference_mul_self m) (P.prod_map_dividedDifference_braidWord b)
    b.dividedDifference (fun _ hω ↦ b.dividedDifference_wordProd hω) v w

/-- **`∂_w` lowers degrees by the length of `w`**: it sends the polynomial functions of degree
`n + ℓ(w)` to those of degree `n`. -/
theorem Base.dividedDifference_mem_homogeneousSubmodule (w : P.weylGroup) {n : ℕ}
    {f : SymmetricAlgebra K (Dual K M)}
    (hf : f ∈ homogeneousSubmodule K (Dual K M) (n + (TauCeti.weylCoxeterSystem P b).length w)) :
    b.dividedDifference w f ∈ homogeneousSubmodule K (Dual K M) n := by
  have h := P.prod_map_dividedDifference_mem_homogeneousSubmodule
    (((TauCeti.weylCoxeterSystem P b).reducedWord w).map Subtype.val)
    (by rwa [List.length_map, CoxeterSystem.length_reducedWord])
  rwa [List.map_map, Function.comp_def, ← Base.dividedDifference] at h

end Base

end RootPairing
