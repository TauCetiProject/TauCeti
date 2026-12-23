/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import TauCeti.RingTheory.CotangentComplex.Model
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicTopology.SimplicialObject.Augment
import TauCeti.AlgebraicTopology.SimplicialObject.Elementwise

/-!
# The complex of differentials in degree `-1`

Let `P•` be a simplicial algebra over a commutative ring `A`, augmented to `B`, such that `P_0 → B`
is surjective with kernel `J`. This file compares the complex of differentials of `P•` in degrees
`-1` and `0` with the naive cotangent complex `J/J² → B ⊗_(P_0) Ω_(P_0/A)` of the presentation
`P_0 → B` (`CategoryTheory.SimplicialObject.Augmented.extension`).

The map `q ↦ d₀ q - d₁ q` from `P_1` to `J/J²` is a derivation
(`CategoryTheory.SimplicialObject.Augmented.toConormal`), through which the differential out of
degree `-1` becomes the differential of the naive cotangent complex. Suppose that `P•` is exact in
the following sense: every element of `J` is `d₀ q` for some `q` with `d₁ q = 0`, and every `q` in
`P_1` with both faces zero is `d₀ t` for some `t` with `d₁ t = d₂ t = 0`. This holds if the
underlying augmented simplicial set of `P•` has an extra degeneracy. Then `J/J²` is the cokernel of
the differential into degree `-1`, so the cohomology in degree `-1` is the first homology of the
naive cotangent complex. No freeness or smoothness is used; if moreover `P_0` is formally smooth
over `A`, the result does not depend on `P•`.

## Main definitions

* `CategoryTheory.SimplicialObject.Augmented.cotangentSpaceIso`: the term in degree `-n` is
  `B ⊗_(P_n) Ω_(P_n/A)`, in the form used by the naive cotangent complex.
* `CategoryTheory.SimplicialObject.Augmented.isColimitToConormal`: the map `toConormal` exhibits
  `J/J²` as the cokernel of the differential into degree `-1`.
* `CategoryTheory.SimplicialObject.Augmented.homologyNegOneIso`: the identification of the
  cohomology in degree `-1` of the complex of differentials of `P•` with
  `ker (J/J² → B ⊗_(P_0) Ω_(P_0/A))`. Its values on classes of cocycles are given by
  `CategoryTheory.SimplicialObject.Augmented.homologyπ_comp_homologyNegOneIso_hom`.

## References

* The Stacks Project, Lemmas 92.11.2 and 92.11.3 (Tags 08RA and 08RB).
-/

public section

noncomputable section

open CategoryTheory Opposite Limits Simplicial TensorProduct

universe u

namespace CategoryTheory.SimplicialObject.Augmented

open TauCeti Algebra

variable {A : Type u} [CommRing A] (P : SimplicialObject.Augmented (CommAlgCat.{u} A))

/-- The presentation `P_n → B` given by the augmentation of `P` in degree `n`, if that is
surjective. The case used for the naive cotangent complex is `n = 0`. -/
abbrev extension {n : ℕ} (h : Function.Surjective (P.augmentation (op ⦋n⦌))) :
    Extension.{u} A P.right :=
  .ofSurjective (P.augmentation (op ⦋n⦌)) h

section Conormal

variable {P}

/-- The kernel of the presentation `P_n → B` is the kernel of the augmentation. -/
@[simp]
lemma mem_ker_extension {n : ℕ} (h : Function.Surjective (P.augmentation (op ⦋n⦌)))
    {x : P.left _⦋n⦌} : x ∈ (P.extension h).ker ↔ P.augmentation _ x = 0 :=
  RingHom.mem_ker

/-- The term in degree `-n` of the complex of differentials is the module `B ⊗_(P_n) Ω_(P_n/A)` of
the naive cotangent complex of the presentation `P_n → B`. -/
def cotangentSpaceIso {n : ℕ} (h : Function.Surjective (P.augmentation (op ⦋n⦌))) :
    P.differentialsComplex.X (-n) ≅ ModuleCat.of P.right (P.extension h).CotangentSpace :=
  differentialsComplex.XIso P n ≪≫ differentials.objIso P _ ≪≫
    tensorDifferentials.isoTensorProduct (T := (P.extension h).Ring) rfl

/-- The isomorphism `cotangentSpaceIso` sends `1 ⊗ dt` to `1 ⊗ dt`. -/
@[simp]
lemma cotangentSpaceIso_hom_D {n : ℕ} (h : Function.Surjective (P.augmentation (op ⦋n⦌)))
    (t : P.left _⦋n⦌) :
    (cotangentSpaceIso h).hom.hom (differentialsComplex.D P n t) =
      (1 : P.right) ⊗ₜ[(P.extension h).Ring] KaehlerDifferential.D A (P.extension h).Ring t := by
  refine (congrArg (fun x ↦ (tensorDifferentials.isoTensorProduct (T := (P.extension h).Ring)
    rfl).hom.hom ((differentials.objIso P _).hom.hom x))
      (differentialsComplex.XIso_hom_D P n t)).trans ?_
  rw [differentials.objIso_hom_D]
  exact tensorDifferentials.isoTensorProduct_hom_D ..

/-- The inverse of `cotangentSpaceIso` sends `b ⊗ dt` to `b • (1 ⊗ dt)`. -/
@[simp]
lemma cotangentSpaceIso_inv_tmul_D {n : ℕ} (h : Function.Surjective (P.augmentation (op ⦋n⦌)))
    (b : P.right) (t : P.left _⦋n⦌) :
    (cotangentSpaceIso h).inv.hom
        (b ⊗ₜ[(P.extension h).Ring] KaehlerDifferential.D A (P.extension h).Ring t) =
      b • differentialsComplex.D P n t := by
  refine (congrArg (fun x ↦ (differentialsComplex.XIso P n).inv.hom
    ((differentials.objIso P _).inv.hom x)) (tensorDifferentials.isoTensorProduct_inv_tmul_D
      (T := (P.extension h).Ring) rfl b t)).trans ?_
  refine ((congrArg (differentialsComplex.XIso P n).inv.hom
    (map_smul (differentials.objIso P _).inv.hom b _)).trans (map_smul _ b _)).trans ?_
  exact congrArg (b • ·) ((congrArg (differentialsComplex.XIso P n).inv.hom
    (differentials.objIso_inv_D P _ t)).trans (differentialsComplex.XIso_inv_D P n t))

variable (hε : Function.Surjective (P.augmentation (op ⦋0⦌)))

/-- The face `dᵢ : P_1 → P_0`, as a homomorphism of presentations of `B`. -/
private def faceHom (i : Fin 2) :
    (P.extension (hom_app_surjective hε (op ⦋1⦌))).Hom (P.extension hε) :=
  .ofAlgHom (P.left.δ (n := 0) i).hom
    (AlgHom.ext fun q ↦ P.augmentation_map (SimplexCategory.δ i).op q)

private lemma map_faceHom_D (i : Fin 2) (q : P.left _⦋1⦌) :
    Extension.CotangentSpace.map (faceHom hε i)
        ((1 : P.right) ⊗ₜ KaehlerDifferential.D A (P.extension _).Ring q) =
      (1 : P.right) ⊗ₜ[(P.extension hε).Ring]
        KaehlerDifferential.D A (P.extension hε).Ring ((P.left.δ (n := 0) i).hom q) :=
  (Extension.CotangentSpace.map_tmul (faceHom hε i) 1 q).trans
    (congrArg (· ⊗ₜ _) (map_one (algebraMap P.right P.right)))

/-- The value in `P_0` of the difference of the two faces, as an element of the kernel of
`P_0 → B`. -/
private lemma coe_subToKer_faceHom (q : P.left _⦋1⦌) :
    ((faceHom hε 0).subToKer (faceHom hε 1) q : (P.extension hε).Ring) =
      (P.left.δ (n := 0) 0).hom q - (P.left.δ (n := 0) 1).hom q :=
  -- By definition, the homomorphism of algebras underlying `faceHom hε i` is the face `dᵢ`.
  Extension.Hom.subToKer_apply_coe (faceHom hε 0) (faceHom hε 1) q

/-- For `q` in `P_1`, the difference `d₀ q - d₁ q` is in the kernel of `P_0 → B`. -/
lemma δ_sub_δ_mem_ker (q : P.left _⦋1⦌) :
    (P.left.δ (n := 0) 0).hom q - (P.left.δ (n := 0) 1).hom q ∈ (P.extension hε).ker :=
  coe_subToKer_faceHom hε q ▸ ((faceHom hε 0).subToKer (faceHom hε 1) q).property

/-- The `B`-linear map `B ⊗_(P_1) Ω_(P_1/A) ⟶ J/J²` sending `1 ⊗ dq` to the class of
`d₀ q - d₁ q`, for `J` the kernel of `P_0 → B`. It is Mathlib's difference `Extension.Hom.sub` of
the two faces, as homomorphisms of presentations of `B`. -/
def toConormal :
    P.differentialsComplex.X (-1) ⟶ ModuleCat.of P.right (P.extension hε).Cotangent :=
  (cotangentSpaceIso (hom_app_surjective hε _)).hom ≫
    ModuleCat.ofHom ((faceHom hε 0).sub (faceHom hε 1))

/-- The map `toConormal` sends `1 ⊗ dq` to the class of `d₀ q - d₁ q`. -/
@[simp]
lemma toConormal_D (q : P.left _⦋1⦌) :
    (toConormal hε).hom (differentialsComplex.D P 1 q) =
      Extension.Cotangent.mk (P := P.extension hε) ⟨_, δ_sub_δ_mem_ker hε q⟩ :=
  (congrArg ((faceHom hε 0).sub (faceHom hε 1)) (cotangentSpaceIso_hom_D _ q)).trans <|
    (Extension.Hom.sub_one_tmul ..).trans <|
      congrArg Extension.Cotangent.mk (Subtype.ext (coe_subToKer_faceHom hε q))

/-- The differential out of degree `-1` is `toConormal` followed by the differential of the naive
cotangent complex. -/
@[reassoc]
lemma d_comp_cotangentSpaceIso_hom :
    P.differentialsComplex.d (-1) 0 ≫ (cotangentSpaceIso hε).hom =
      toConormal hε ≫ ModuleCat.ofHom (P.extension hε).cotangentComplex :=
  differentialsComplex.X_hom_ext (n := 1) fun q ↦ by
    refine (congrArg (cotangentSpaceIso hε).hom.hom
      (differentialsComplex.d_neg_one_zero q)).trans ?_
    rw [map_sub, cotangentSpaceIso_hom_D, cotangentSpaceIso_hom_D]
    refine Eq.trans ?_ (congrArg ((P.extension hε).cotangentComplex ∘ₗ
      (faceHom hε 0).sub (faceHom hε 1)) (cotangentSpaceIso_hom_D _ q)).symm
    refine Eq.trans ?_ (LinearMap.congr_fun
      (Extension.CotangentSpace.map_sub_map (faceHom hε 0) (faceHom hε 1)) _)
    exact (congrArg₂ (· - ·) (map_faceHom_D hε 0 q) (map_faceHom_D hε 1 q)).symm

/-- The map `toConormal` vanishes on the image of the differential into degree `-1`. -/
@[reassoc (attr := simp)]
lemma d_comp_toConormal : P.differentialsComplex.d (-2) (-1) ≫ toConormal hε = 0 :=
  differentialsComplex.X_hom_ext (n := 2) fun t ↦ by
    refine (congrArg (toConormal hε).hom (differentialsComplex.d_neg_two_neg_one t)).trans ?_
    rw [map_add, map_sub, toConormal_D, toConormal_D, toConormal_D, ← map_sub, ← map_add]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    have h₀₀ : (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 1).hom t) =
        (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 0).hom t) :=
      P.left.δ_comp_δ_apply (i := 0) (j := 0) le_rfl t
    have h₀₁ : (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 2).hom t) =
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 0).hom t) :=
      P.left.δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) t
    have h₁₁ : (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 2).hom t) =
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 1).hom t) :=
      P.left.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t
    -- The value of a sum of elements of the kernel `J` is the sum of their values in `P_0`.
    change (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 0).hom t) -
      (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 0).hom t) -
      ((P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 1).hom t) -
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 1).hom t)) +
      ((P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 2).hom t) -
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 2).hom t)) = 0
    linear_combination -h₀₀ + h₀₁ - h₁₁

end Conormal

section Exact

variable {P} (hε : Function.Surjective (P.augmentation (op ⦋0⦌)))
  (hP : ∀ t, P.augmentation (op ⦋0⦌) t = 0 →
    ∃ q, (P.left.δ (n := 0) 0).hom q = t ∧ (P.left.δ (n := 0) 1).hom q = 0)
  (hP₁ : ∀ q, (P.left.δ (n := 0) 0).hom q = 0 → (P.left.δ (n := 0) 1).hom q = 0 →
    ∃ t, (P.left.δ (n := 1) 0).hom t = q ∧ (P.left.δ (n := 1) 1).hom t = 0 ∧
      (P.left.δ (n := 1) 2).hom t = 0)
  {M : ModuleCat.{u} P.right} {k : P.differentialsComplex.X (-1) ⟶ M}
  (hk : P.differentialsComplex.d (-2) (-1) ≫ k = 0)

include hk in
private lemma apply_faces (t : P.left _⦋2⦌) :
    k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 0).hom t)) -
      k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 1).hom t)) +
        k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 2).hom t)) = 0 := by
  rw [← map_sub, ← map_add]
  exact (congrArg k.hom (differentialsComplex.d_neg_two_neg_one t)).symm.trans
    (ConcreteCategory.congr_hom hk (differentialsComplex.D P 2 t))

include hP₁ hk in
/-- A linear map killing the image of the differential takes the same value on `1 ⊗ dq` and
`1 ⊗ dr` if `q` and `r` have the same faces. -/
private lemma apply_D_eq_of_δ_eq {q r : P.left _⦋1⦌}
    (h : ∀ i : Fin 2, (P.left.δ (n := 0) i).hom q = (P.left.δ (n := 0) i).hom r) :
    k.hom (differentialsComplex.D P 1 q) = k.hom (differentialsComplex.D P 1 r) := by
  obtain ⟨t, h₀, h₁, h₂⟩ := hP₁ (q - r) (by rw [map_sub, h, sub_self])
    (by rw [map_sub, h, sub_self])
  have ht := apply_faces hk t
  rw [h₀, h₁, h₂, sub_add_cancel, differentialsComplex.D_sub, map_sub] at ht
  exact sub_eq_zero.1 ht

include hk in
/-- A linear map killing the image of the differential vanishes on the differentials of degenerate
elements. -/
private lemma apply_D_σ (p : P.left _⦋0⦌) :
    k.hom (differentialsComplex.D P 1 ((P.left.σ (n := 0) 0).hom p)) = 0 := by
  have h := apply_faces hk ((P.left.σ (n := 1) 0).hom ((P.left.σ (n := 0) 0).hom p))
  have h₀ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 0).hom ((P.left.σ (n := 1) 0).hom x) = x :=
    P.left.δ_comp_σ_self_apply 0 x
  have h₁ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 1).hom ((P.left.σ (n := 1) 0).hom x) = x :=
    P.left.δ_comp_σ_succ_apply 0 x
  have h₂ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 2).hom ((P.left.σ (n := 1) 0).hom x) =
      (P.left.σ (n := 0) 0).hom ((P.left.δ (n := 0) 1).hom x) :=
    P.left.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  have h₃ : (P.left.δ (n := 0) 1).hom ((P.left.σ (n := 0) 0).hom p) = p :=
    P.left.δ_comp_σ_succ_apply 0 p
  rwa [h₀, h₁, h₂, h₃, sub_self, zero_add] at h

include hP hP₁ hk in
/-- The module `J/J²` is the cokernel of the differential into degree `-1`: a linear map `k` killing
the image of the differential sends the class of `x` in `J` to `k(1 ⊗ dq)`, for any `q` with
`d₀ q = x` and `d₁ q = 0`. -/
private lemma exists_toConormal_comp :
    ∃ l : ModuleCat.of P.right (P.extension hε).Cotangent ⟶ M, toConormal hε ≫ l = k := by
  let E := P.extension hε
  choose s hs₀ hs₁ using fun x : E.ker ↦ hP x.val
    ((mem_ker_extension hε).1 x.property)
  let g₀ (x : E.ker) : M := k.hom (differentialsComplex.D P 1 (s x))
  -- The value of `k` on `1 ⊗ dq` depends only on the faces of `q`.
  have hg₀ (x : E.ker) (q : P.left _⦋1⦌) (h₀ : (P.left.δ (n := 0) 0).hom q = x.val)
      (h₁ : (P.left.δ (n := 0) 1).hom q = 0) :
      g₀ x = k.hom (differentialsComplex.D P 1 q) :=
    apply_D_eq_of_δ_eq hP₁ hk (Fin.forall_fin_two.2
      ⟨(hs₀ x).trans h₀.symm, (hs₁ x).trans h₁.symm⟩)
  let : Module E.Ring M := Module.compHom M (algebraMap E.Ring P.right)
  have : IsScalarTower E.Ring P.right M := .of_compHom E.Ring P.right M
  have hσ₀ (p : P.left _⦋0⦌) : (P.left.δ (n := 0) 0).hom ((P.left.σ (n := 0) 0).hom p) = p :=
    P.left.δ_comp_σ_self_apply 0 p
  have hσ₁ (p : P.left _⦋0⦌) : (P.left.δ (n := 0) 1).hom ((P.left.σ (n := 0) 0).hom p) = p :=
    P.left.δ_comp_σ_succ_apply 0 p
  have hadd (x y : E.ker) : g₀ (x + y) = g₀ x + g₀ y := by
    rw [hg₀ (x + y) (s x + s y) (by rw [map_add, hs₀, hs₀]; rfl)
      (by rw [map_add, hs₁, hs₁, add_zero]), differentialsComplex.D_add, map_add]
  have hsmul (p : E.Ring) (x : E.ker) : g₀ (p • x) = P.augmentation _ p • g₀ x := by
    have hεσ : P.augmentation _ ((P.left.σ (n := 0) 0).hom p) = P.augmentation _ p :=
      P.augmentation_map (SimplexCategory.σ 0).op p
    rw [hg₀ (p • x) ((P.left.σ (n := 0) 0).hom p * s x)
      (by rw [map_mul, hs₀]; exact congrArg (· * x.val) (hσ₀ p))
      (by rw [map_mul, hs₁, mul_zero])]
    refine (congrArg k.hom (differentialsComplex.D_mul P 1 _ _)).trans ?_
    rw [map_add, map_smul, map_smul]
    exact (congrArg₂ (· + ·) (congrArg (· • _) hεσ)
      ((congrArg (_ • ·) (apply_D_σ hk p)).trans (smul_zero _))).trans (add_zero _)
  let g : E.ker →ₗ[E.Ring] M := { toFun := g₀, map_add' := hadd, map_smul' := hsmul }
  let l : E.Cotangent →ₗ[P.right] M := g.liftBaseChange P.right ∘ₗ E.cotangentEquiv.symm.toLinearMap
  have hl (x : E.ker) : l (Extension.Cotangent.mk x) = g₀ x := by
    have hx : E.cotangentEquiv.symm (Extension.Cotangent.mk x) = 1 ⊗ₜ x := by
      rw [LinearEquiv.symm_apply_eq, Extension.cotangentEquiv_tmul, one_smul]
    -- The function underlying `g` is `g₀` by definition.
    exact (congrArg (g.liftBaseChange P.right) hx).trans (LinearMap.liftBaseChange_one_tmul ..)
  refine ⟨ModuleCat.ofHom l, differentialsComplex.X_hom_ext (n := 1) fun q ↦ ?_⟩
  refine ((congrArg l (toConormal_D hε q)).trans (hl _)).trans ?_
  -- The element `q - σ₀ d₁ q` has faces `d₀ q - d₁ q` and `0`.
  refine (hg₀ ⟨_, δ_sub_δ_mem_ker hε q⟩
    (q - (P.left.σ (n := 0) 0).hom ((P.left.δ (n := 0) 1).hom q))
    (by rw [map_sub, hσ₀]) (by rw [map_sub, hσ₁, sub_self])).trans ?_
  rw [differentialsComplex.D_sub, map_sub, apply_D_σ hk, sub_zero]

include hP in
/-- If every element of the kernel of `P_0 → B` is `d₀ q` for some `q` with `d₁ q = 0`, then
`toConormal` is an epimorphism. -/
lemma epi_toConormal : Epi (toConormal hε) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  obtain ⟨q, hq₀, hq₁⟩ := hP x ((mem_ker_extension hε).1 hx)
  refine ⟨differentialsComplex.D P 1 q, (toConormal_D hε q).trans
    (congrArg _ (Subtype.ext ?_))⟩
  exact (congrArg₂ (· - ·) hq₀ hq₁).trans (sub_zero x)

/-- **The conormal module as a cokernel.** Suppose that `P_0 → B` is surjective with kernel `J`,
that every element of `J` is `d₀ q` for some `q` in `P_1` with `d₁ q = 0`, and that every `q` in
`P_1` with both faces zero is `d₀ t` for some `t` in `P_2` with `d₁ t = d₂ t = 0`. Then `toConormal`
exhibits `J/J²` as the cokernel of the differential into degree `-1`. -/
def isColimitToConormal :
    IsColimit (CokernelCofork.ofπ (f := P.differentialsComplex.d (-2) (-1)) (toConormal hε)
      (d_comp_toConormal hε)) :=
  haveI := epi_toConormal hε hP
  CokernelCofork.IsColimit.ofπ' _ _ fun _ hk ↦
    ⟨(exists_toConormal_comp hε hP hP₁ hk).choose,
      (exists_toConormal_comp hε hP hP₁ hk).choose_spec⟩

/-- The conormal module `J/J²` and the first homology of the naive cotangent complex compute the
cohomology in degree `-1`. -/
private def rightHomologyData : (P.differentialsComplex.sc' (-2) (-1) 0).RightHomologyData :=
  let hp := isColimitToConormal hε hP hP₁
  let g' := hp.desc (CokernelCofork.ofπ _ (P.differentialsComplex.sc' (-2) (-1) 0).zero)
  have hg' : g' ≫ (cotangentSpaceIso hε).hom =
      ModuleCat.ofHom (P.extension hε).cotangentComplex := by
    have := epi_toConormal hε hP
    rw [← cancel_epi (toConormal hε), ← d_comp_cotangentSpaceIso_hom, ← Category.assoc]
    exact congrArg (· ≫ _) (hp.fac _ WalkingParallelPair.one)
  have wι : ModuleCat.ofHom Extension.h1Cotangentι ≫ g' = 0 := by
    rw [← cancel_mono (cotangentSpaceIso hε).hom, Category.assoc, zero_comp]
    refine (congrArg (_ ≫ ·) hg').trans ?_
    exact ModuleCat.hom_ext
      (P.extension hε).exact_hCotangentι_cotangentComplex.linearMap_comp_eq_zero
  { Q := ModuleCat.of P.right (P.extension hε).Cotangent
    H := ModuleCat.of P.right (P.extension hε).H1Cotangent
    p := toConormal hε
    ι := ModuleCat.ofHom Extension.h1Cotangentι
    wp := d_comp_toConormal hε
    hp := hp
    wι := wι
    -- By definition, `H1Cotangent` is the kernel of `cotangentComplex`.
    hι := isKernelOfComp (cotangentSpaceIso hε).hom _
      (ModuleCat.kernelIsLimit (ModuleCat.ofHom (P.extension hε).cotangentComplex)) wι hg' }

/-- **Degree `-1` of the complex of differentials.** Let `P` be a simplicial `A`-algebra augmented
to `B`. Suppose that `P_0 → B` is surjective with kernel `J`, that every element of `J` is `d₀ q`
for some `q` in `P_1` with `d₁ q = 0`, and that every `q` in `P_1` with both faces zero is `d₀ t`
for some `t` in `P_2` with `d₁ t = d₂ t = 0`. Then the cohomology of the complex of differentials of
`P` in degree `-1` is the first homology of the naive cotangent complex
`J/J² → B ⊗_(P_0) Ω_(P_0/A)` of the presentation `P_0 → B`. -/
def homologyNegOneIso : P.differentialsComplex.homology (-1) ≅
    ModuleCat.of P.right (P.extension hε).H1Cotangent :=
  P.differentialsComplex.homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (rightHomologyData hε hP hP₁).homologyIso

/-- The isomorphism `homologyNegOneIso` sends the class of a cocycle to its image in `J/J²`, so the
class of `∑ bᵢ ⊗ dqᵢ` goes to the class of `∑ bᵢ (d₀ qᵢ - d₁ qᵢ)`. -/
lemma homologyπ_comp_homologyNegOneIso_hom :
    P.differentialsComplex.homologyπ (-1) ≫ (homologyNegOneIso hε hP hP₁).hom ≫
        ModuleCat.ofHom Extension.h1Cotangentι =
      P.differentialsComplex.iCycles (-1) ≫ toConormal hε := by
  let d := rightHomologyData hε hP hP₁
  let e := P.differentialsComplex.homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)
  have h : P.differentialsComplex.homologyπ (-1) ≫ e.hom ≫ d.homologyIso.hom ≫ d.ι =
      P.differentialsComplex.iCycles (-1) ≫ d.p := by
    rw [d.homologyIso_hom_comp_ι, HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homology_π_ι_assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc,
      d.pOpcycles_comp_opcyclesIso_hom]
  -- By definition, `homologyNegOneIso` is `e ≪≫ d.homologyIso`, and the maps `ι` and `p` of
  -- `rightHomologyData` are `h1Cotangentι` and `toConormal`.
  exact (congrArg (P.differentialsComplex.homologyπ (-1) ≫ ·) (Category.assoc ..)).trans h

end Exact

end CategoryTheory.SimplicialObject.Augmented
