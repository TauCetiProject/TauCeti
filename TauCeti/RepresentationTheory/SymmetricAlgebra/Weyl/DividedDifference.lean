/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.RepresentationTheory.SymmetricAlgebra.DividedDifference
public import TauCeti.RepresentationTheory.Weyl.Reflections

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
indexed by the Weyl group, in the degrees given by lengths; that construction is carried out in
`TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.CoinvariantBasis`.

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

The structure follows the braid relations for the integral Demazure operators on `ℤ[M]` in
`TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Braid` (`RootPairing.demazureOperator_braid_three`
and its siblings, and `RootPairing.prod_map_demazureOperator_braidWord`): the same four rank-two
configurations, and the same passage to the base through
`RootPairing.Base.prod_map_braidWord_eq_of_rankTwo` and Matsumoto's theorem.

## Main definitions

* `RootPairing.dividedDifference`: the divided-difference operator `∂ᵢ` of a root, as a linear map
  over the invariants `Sym(M*)^W`.
* `RootPairing.Base.dividedDifference`: the divided-difference operator `∂_w` of a Weyl group
  element relative to a base, the product of the `∂ᵢ` along a reduced word for `w`.

## Main results

* `RootPairing.ι_coroot'_mul_dividedDifference`: the defining identity `αᵢ^∨ · ∂ᵢ f = f - sᵢ f`,
  and `RootPairing.dividedDifference_eq_zero_iff`: `∂ᵢ f = 0` exactly when `sᵢ f = f`.
* `RootPairing.dividedDifference_ι` and `RootPairing.dividedDifference_mul`: `∂ᵢ φ = φ(αᵢ)` on a
  linear form `φ`, and the twisted Leibniz rule `∂ᵢ (f g) = ∂ᵢ f · g + sᵢ f · ∂ᵢ g`.
* `RootPairing.dividedDifference_dividedDifference` and `RootPairing.dividedDifference_mul_self`:
  `∂ᵢ² = 0`.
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
* `RootPairing.algebraMap_symmetricAlgebraAut_dividedDifference`: the expansion
  `σ_w (∂ₖ g) = (σ_w g - σ_{w sₖ} g) / σ_w(αₖ^∨)` in the fraction field, with
  `RootPairing.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero` and
  `RootPairing.algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot'` for the denominators.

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
    (P.sub_weylGroupRootRep_dual_ofIdx_mem_span i)
    (SymmetricAlgebra.isLeftRegular_ι (P.coroot'_ne_zero i))

/-- The divided-difference operator of a root is the divided-difference operator
`SymmetricAlgebra.dividedDifference` of the reflection `sᵢ` acting on linear forms, with
divisor the coroot `αᵢ^∨`. -/
theorem dividedDifference_apply (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    P.dividedDifference i f =
      SymmetricAlgebra.dividedDifference (P.weylGroupRootRep.dual (weylGroup.ofIdx P i))
        (P.coroot' i) (P.sub_weylGroupRootRep_dual_ofIdx_mem_span i)
        (SymmetricAlgebra.isLeftRegular_ι (P.coroot'_ne_zero i)) f := by
  rw [dividedDifference, Representation.symmetricAlgebraDividedDifference_apply]

/-- The defining identity of the divided-difference operator: `αᵢ^∨ · ∂ᵢ f = f - sᵢ f`. -/
@[simp]
theorem ι_coroot'_mul_dividedDifference (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    SymmetricAlgebra.ι K (Dual K M) (P.coroot' i) * P.dividedDifference i f =
      f - P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f := by
  rw [dividedDifference_apply, Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.ι_mul_dividedDifference f

/-- The divided difference `∂ᵢ f` is the unique `g` with `αᵢ^∨ · g = f - sᵢ f`. -/
theorem dividedDifference_eq_iff {i : ι} {f g : SymmetricAlgebra K (Dual K M)} :
    P.dividedDifference i f = g ↔
      SymmetricAlgebra.ι K (Dual K M) (P.coroot' i) * g =
        f - P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f := by
  rw [dividedDifference_apply, Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.dividedDifference_eq_iff

/-- The divided difference `∂ᵢ f` vanishes exactly when `f` is fixed by the reflection `sᵢ`. -/
@[simp]
theorem dividedDifference_eq_zero_iff {i : ι} {f : SymmetricAlgebra K (Dual K M)} :
    P.dividedDifference i f = 0 ↔
      P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f = f := by
  rw [dividedDifference_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- The divided difference of a scalar vanishes. -/
@[simp]
theorem dividedDifference_algebraMap (i : ι) (c : K) :
    P.dividedDifference i (algebraMap K (SymmetricAlgebra K (Dual K M)) c) = 0 := by
  rw [dividedDifference_apply]
  exact SymmetricAlgebra.dividedDifference_algebraMap c

/-- On a linear form `φ`, the divided difference is the scalar `φ(αᵢ)`. -/
@[simp]
theorem dividedDifference_ι (i : ι) (φ : Dual K M) :
    P.dividedDifference i (SymmetricAlgebra.ι K (Dual K M) φ) =
      algebraMap K (SymmetricAlgebra K (Dual K M)) (φ (P.root i)) := by
  rw [dividedDifference_apply]
  exact SymmetricAlgebra.dividedDifference_ι
    (by rw [P.weylGroupRootRep_dual_ofIdx_apply, sub_sub_cancel])

/-- **The twisted Leibniz rule** `∂ᵢ (f g) = ∂ᵢ f · g + sᵢ f · ∂ᵢ g`. -/
theorem dividedDifference_mul (i : ι) (f g : SymmetricAlgebra K (Dual K M)) :
    P.dividedDifference i (f * g) =
      P.dividedDifference i f * g +
        P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) f *
          P.dividedDifference i g := by
  rw [dividedDifference_apply, dividedDifference_apply, dividedDifference_apply,
    Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.dividedDifference_mul f g

/-- The image of `∂ᵢ` is fixed by the reflection `sᵢ`.

This is intentionally not a simp lemma: its left-hand side is not in simp normal form, since
`Representation.symmetricAlgebra_apply` and `Representation.dual_apply` rewrite the action of `sᵢ`
first. Its applied consequence `RootPairing.dividedDifference_dividedDifference` is a simp
lemma. -/
theorem symmetricAlgebra_ofIdx_dividedDifference (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    P.weylGroupRootRep.dual.symmetricAlgebra (weylGroup.ofIdx P i) (P.dividedDifference i f) =
      P.dividedDifference i f := by
  rw [dividedDifference_apply, Representation.symmetricAlgebra_apply]
  exact SymmetricAlgebra.map_dividedDifference_eq
    (fun φ ↦ by rw [← mul_apply_eq_comp, ← map_mul, weylGroup.ofIdx_mul_self, map_one,
      one_apply_eq_self]) f

/-- Applying the divided-difference operator of a root twice gives zero: `∂ᵢ (∂ᵢ f) = 0`. -/
@[simp]
theorem dividedDifference_dividedDifference (i : ι) (f : SymmetricAlgebra K (Dual K M)) :
    P.dividedDifference i (P.dividedDifference i f) = 0 :=
  P.dividedDifference_eq_zero_iff.2 (P.symmetricAlgebra_ofIdx_dividedDifference i f)

/-- **The divided-difference operator of a root squares to zero**: `∂ᵢ² = 0`. -/
@[simp]
theorem dividedDifference_mul_self (i : ι) :
    P.dividedDifference i * P.dividedDifference i = 0 :=
  LinearMap.ext (P.dividedDifference_dividedDifference i)

/-- **The divided-difference operator lowers degrees by one**: it sends the polynomial functions of
degree `n + 1` to those of degree `n`. -/
theorem dividedDifference_mem_homogeneousSubmodule (i : ι) {n : ℕ}
    {f : SymmetricAlgebra K (Dual K M)} (hf : f ∈ homogeneousSubmodule K (Dual K M) (n + 1)) :
    P.dividedDifference i f ∈ homogeneousSubmodule K (Dual K M) n := by
  rw [dividedDifference_apply]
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
theorem algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero (w : P.weylGroup) (k : ι) :
    algebraMap _ (FractionRing (SymmetricAlgebra K (Dual K M)))
      (P.weylGroupRootRep.dual.symmetricAlgebraAut w
        (SymmetricAlgebra.ι K (Dual K M) (P.coroot' k))) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    map_eq_zero_iff _ (P.weylGroupRootRep.dual.symmetricAlgebraAut w).injective,
    map_eq_zero_iff _ (SymmetricAlgebra.ι_injective K _)]
  exact P.coroot'_ne_zero k

/-- The defining identity transported by `σ_w` and read in the fraction field:
`σ_w (∂ₖ g) = (σ_w g - σ_{w sₖ} g) / σ_w(αₖ^∨)`. -/
theorem algebraMap_symmetricAlgebraAut_dividedDifference (w : P.weylGroup) (k : ι)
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
theorem algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot' (w : P.weylGroup) (m k : ι) :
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
  simp only [algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot', hij, hji, map_zero]
  ring

/-- **The braid relation of length three** for the divided-difference operators of two roots with
Cartan entries `-1` and `-1`, the `A₂` configuration: `∂ᵢ ∂ⱼ ∂ᵢ = ∂ⱼ ∂ᵢ ∂ⱼ`. -/
theorem dividedDifference_braid_three (hij : P.pairing i j = -1) (hji : P.pairing j i = -1) :
    P.dividedDifference i * P.dividedDifference j * P.dividedDifference i =
      P.dividedDifference j * P.dividedDifference i * P.dividedDifference j := by
  have hg : 1 * weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j =
      1 * weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i := by
    rw [one_mul, one_mul]
    exact weylGroup.ofIdx_braid_three P j i (by rw [hij, hji]; norm_num)
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference,
    symmetricAlgebraAut_mul_ofIdx_dividedDifference, hg]
  field_simp (disch := exact P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero _ _)
  -- Write the transported coroots in terms of `αᵢ^∨` and `αⱼ^∨`.
  simp only [algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot', pairing_same, hij, hji]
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
    rw [one_mul, one_mul]
    exact weylGroup.ofIdx_braid_four P j i (by rw [hij, hji]; norm_num)
  refine P.ext_algebraMap_symmetricAlgebraAut_one fun f ↦ ?_
  -- Expand both products in the fraction field as combinations of the translates of `f`.
  simp only [mul_apply_eq_comp, algebraMap_symmetricAlgebraAut_dividedDifference,
    symmetricAlgebraAut_mul_ofIdx_dividedDifference, hg]
  field_simp (disch := exact P.algebraMap_symmetricAlgebraAut_ι_coroot'_ne_zero _ _)
  -- Write the transported coroots in terms of `αᵢ^∨` and `αⱼ^∨`.
  simp only [algebraMap_symmetricAlgebraAut_mul_ofIdx_ι_coroot', pairing_same, hij, hji]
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
    rw [one_mul, one_mul]
    exact weylGroup.ofIdx_braid_six P j i (by rw [hij, hji]; norm_num)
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
        fun m : b.support ↦ P.dividedDifference m).prod :=
  b.prod_map_braidWord_eq_of_rankTwo (fun m ↦ P.dividedDifference m)
    (fun _ _ h ↦ P.commute_dividedDifference_of_isOrthogonal h)
    (fun _ _ ↦ P.dividedDifference_braid_three) (fun _ _ ↦ P.dividedDifference_braid_four)
    (fun _ _ ↦ P.dividedDifference_braid_six) k l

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
