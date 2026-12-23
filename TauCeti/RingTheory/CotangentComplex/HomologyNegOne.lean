/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Extension.ExtendScalars
public import TauCeti.RingTheory.CotangentComplex.Basic

/-!
# The cotangent complex in degree `-1`

For an algebra `B` over a commutative ring `A`, the cohomology in degree `-1` of the cotangent
complex `L_(B/A)` is Mathlib's `Algebra.H1Cotangent A B`, the first homology of the naive cotangent
complex `J/J² → B ⊗_P Ω_(P/A)` of a presentation `0 → J → P → B → 0` by a polynomial algebra. If
`A → B` is surjective with kernel `I`, this is the conormal module `I/I²`. The cotangent complex
therefore retains more than the module of Kähler differentials, which vanishes in this case.

The computation is made for any simplicial `A`-algebra `P•` augmented to `B` whose underlying
augmented simplicial set has an extra degeneracy. Its presentation is `P_0 → B`, with kernel `J`.
The map `q ↦ d₀ q - d₁ q` from `P_1` to `J/J²` is a derivation
(`CategoryTheory.SimplicialObject.Augmented.toConormal`). It identifies `J/J²` with the cokernel of
the differential into degree `-1`, and the differential out of degree `-1` with the differential of
the naive cotangent complex. No freeness or smoothness is used; if moreover `P_0` is formally smooth
over `A`, the result does not depend on `P•`.

## Main definitions

* `CategoryTheory.SimplicialObject.Augmented.homologyNegOneIso`: the identification of the
  cohomology in degree `-1` of the complex of differentials of `P•` with
  `ker (J/J² → B ⊗_(P_0) Ω_(P_0/A))`.
* `Algebra.CotangentComplex.homologyNegOneIso`: the isomorphism `H⁻¹(L_(B/A)) ≅ H1Cotangent A B`.
* `Algebra.CotangentComplex.homologyNegOneIsoConormal`: the isomorphism `H⁻¹(L_(B/A)) ≅ I/I²`, for
  `A → B` surjective with kernel `I`.

## References

* The Stacks Project, Lemmas 92.11.2 and 92.11.3 (Tags 08RA and 08RB).
-/

public section

noncomputable section

open CategoryTheory Opposite Limits Simplicial TensorProduct

universe w u

namespace CategoryTheory.SimplicialObject.Augmented

open TauCeti Algebra

variable {A : Type u} [CommRing A] (P : SimplicialObject.Augmented (CommAlgCat.{u} A))
  (hε : Function.Surjective (P.augmentation (op ⦋0⦌)))

/-- The presentation `P_0 → B` of the algebra `B` resolved by `P`. -/
abbrev extension : Extension.{u} A P.right :=
  .ofSurjective (P.augmentation (op ⦋0⦌)) hε

section Conormal

variable {P}

/-- The class in `J/J²` of an element of the kernel `J` of `P_0 → B`. -/
private def conormalMk (x : P.left _⦋0⦌) (hx : P.augmentation _ x = 0) :
    (P.extension hε).Cotangent :=
  Extension.Cotangent.mk (P := P.extension hε) ⟨x, hx⟩

private lemma conormalMk_add (x y : P.left _⦋0⦌) (hx : P.augmentation _ x = 0)
    (hy : P.augmentation _ y = 0) (hxy : P.augmentation _ (x + y) = 0) :
    conormalMk hε (x + y) hxy = conormalMk hε x hx + conormalMk hε y hy :=
  map_add (Extension.Cotangent.mk (P := P.extension hε)) ⟨x, hx⟩ ⟨y, hy⟩

private lemma conormalMk_mul (p x : P.left _⦋0⦌) (hx : P.augmentation _ x = 0)
    (hpx : P.augmentation _ (p * x) = 0) :
    conormalMk hε (p * x) hpx = P.augmentation _ p • conormalMk hε x hx :=
  ((Extension.Cotangent.mk (P := P.extension hε)).map_smul p ⟨x, hx⟩).trans
    (algebraMap_smul (R := (P.extension hε).Ring) P.right p _).symm

private lemma conormalMk_congr {x y : P.left _⦋0⦌} (h : x = y) (hx : P.augmentation _ x = 0)
    (hy : P.augmentation _ y = 0) : conormalMk hε x hx = conormalMk hε y hy := by
  subst h
  rfl

private lemma augmentation_δ (i : Fin 2) (q : P.left _⦋1⦌) :
    P.augmentation _ ((P.left.δ (n := 0) i).hom q) = P.augmentation _ q :=
  P.augmentation_map (SimplexCategory.δ i).op q

private lemma augmentation_δ_sub_δ (q : P.left _⦋1⦌) :
    P.augmentation _ ((P.left.δ (n := 0) 0).hom q - (P.left.δ (n := 0) 1).hom q) = 0 := by
  rw [map_sub, augmentation_δ, augmentation_δ, sub_self]

/-- The `B`-linear map `B ⊗_(P_1) Ω_(P_1/A) ⟶ J/J²` sending `1 ⊗ dq` to the class of
`d₀ q - d₁ q`, for `J` the kernel of `P_0 → B`. -/
def toConormal :
    P.differentialsComplex.X (-1) ⟶ ModuleCat.of P.right (P.extension hε).Cotangent :=
  (differentialsComplex.XIso P 1).hom ≫ (differentials.objIso P _).hom ≫
    tensorDifferentials.desc (M := ModuleCat.of P.right (P.extension hε).Cotangent)
      (fun q ↦ conormalMk hε _ (augmentation_δ_sub_δ q))
      (fun q r ↦ by
        rw [← conormalMk_add hε _ _ _ _ (by
          rw [map_add, augmentation_δ_sub_δ, augmentation_δ_sub_δ, add_zero])]
        exact conormalMk_congr hε (by rw [map_add, map_add]; ring) _ _)
      (fun q r ↦ by
        -- `d₀(q r) - d₁(q r) = d₀ q (d₀ r - d₁ r) + d₁ r (d₀ q - d₁ q)`.
        have h (i : Fin 2) (x y : P.left _⦋1⦌) : P.augmentation _ ((P.left.δ (n := 0) i).hom x *
            ((P.left.δ (n := 0) 0).hom y - (P.left.δ (n := 0) 1).hom y)) = 0 := by
          rw [map_mul, augmentation_δ_sub_δ, mul_zero]
        have h₀ := conormalMk_mul hε _ _ (augmentation_δ_sub_δ r) (h 0 q r)
        have h₁ := conormalMk_mul hε _ _ (augmentation_δ_sub_δ q) (h 1 r q)
        rw [augmentation_δ] at h₀ h₁
        refine Eq.trans ?_ (congrArg₂ (· + ·) h₀ h₁)
        rw [← conormalMk_add hε _ _ _ _ (by rw [map_add, h, h, add_zero])]
        exact conormalMk_congr hε (by rw [map_mul, map_mul]; ring) _ _)
      (fun a ↦ (conormalMk_congr hε (by rw [AlgHom.commutes, AlgHom.commutes, sub_self]) _
        (map_zero _)).trans (map_zero (Extension.Cotangent.mk (P := P.extension hε))))

/-- The map `toConormal` sends `1 ⊗ dq` to the class of `d₀ q - d₁ q`. -/
lemma toConormal_D (q : P.left _⦋1⦌)
    (hq : (P.left.δ (n := 0) 0).hom q - (P.left.δ (n := 0) 1).hom q ∈ (P.extension hε).ker) :
    (toConormal hε).hom (differentialsComplex.D P 1 q) =
      Extension.Cotangent.mk (P := P.extension hε) ⟨_, hq⟩ := by
  refine (congrArg (fun x ↦ (tensorDifferentials.desc _ _ _ _).hom
    ((differentials.objIso P _).hom.hom x)) (differentialsComplex.XIso_hom_D P 1 q)).trans ?_
  rw [differentials.objIso_hom_D]
  exact tensorDifferentials.desc_D ..

/-- The term in degree zero of the complex of differentials is the module `B ⊗_(P_0) Ω_(P_0/A)` of
the naive cotangent complex. -/
private def cotangentSpaceIso :
    P.differentialsComplex.X 0 ≅ ModuleCat.of P.right (P.extension hε).CotangentSpace :=
  differentialsComplex.XIso P 0 ≪≫ differentials.objIso P _ ≪≫
    tensorDifferentials.isoTensorProduct (T := (P.extension hε).Ring) rfl

private lemma cotangentSpaceIso_hom_D (t : P.left _⦋0⦌) :
    (cotangentSpaceIso hε).hom.hom (differentialsComplex.D P 0 t) =
      (1 : P.right) ⊗ₜ[(P.extension hε).Ring] KaehlerDifferential.D A (P.extension hε).Ring t := by
  refine (congrArg (fun x ↦ (tensorDifferentials.isoTensorProduct (T := (P.extension hε).Ring)
    rfl).hom.hom ((differentials.objIso P _).hom.hom x))
      (differentialsComplex.XIso_hom_D P 0 t)).trans ?_
  rw [differentials.objIso_hom_D]
  exact tensorDifferentials.isoTensorProduct_hom_D ..

/-- The differential out of degree `-1` is `toConormal` followed by the differential of the naive
cotangent complex. -/
private lemma d_comp_cotangentSpaceIso_hom :
    P.differentialsComplex.d (-1) 0 ≫ (cotangentSpaceIso hε).hom =
      toConormal hε ≫ ModuleCat.ofHom (P.extension hε).cotangentComplex :=
  differentialsComplex.X_hom_ext (n := 1) fun q ↦ by
    refine (congrArg (cotangentSpaceIso hε).hom.hom
      (differentialsComplex.d_neg_one_zero q)).trans ?_
    rw [map_sub, cotangentSpaceIso_hom_D, cotangentSpaceIso_hom_D]
    refine Eq.trans ?_ (congrArg (P.extension hε).cotangentComplex
      (toConormal_D hε q (augmentation_δ_sub_δ q))).symm
    rw [Extension.cotangentComplex_mk]
    exact ((TensorProduct.tmul_sub ..).symm.trans (congrArg _ (map_sub _ _ _).symm))

private lemma δ_σ (i : Fin 2) (p : P.left _⦋0⦌) :
    (P.left.δ (n := 0) i).hom ((P.left.σ (n := 0) 0).hom p) = p := by
  fin_cases i
  · exact congrArg (fun f ↦ f.hom p) (P.left.δ_comp_σ_self (i := (0 : Fin 1)))
  · exact congrArg (fun f ↦ f.hom p) (P.left.δ_comp_σ_succ (i := (0 : Fin 1)))

private lemma δ_δ {i j : Fin 2} (H : i ≤ j) (t : P.left _⦋2⦌) :
    (P.left.δ (n := 0) i).hom ((P.left.δ (n := 1) j.succ).hom t) =
      (P.left.δ (n := 0) j).hom ((P.left.δ (n := 1) i.castSucc).hom t) :=
  congrArg (fun f ↦ f.hom t) (P.left.δ_comp_δ H)

private lemma d_comp_toConormal : P.differentialsComplex.d (-2) (-1) ≫ toConormal hε = 0 :=
  differentialsComplex.X_hom_ext (n := 2) fun t ↦ by
    refine (congrArg (toConormal hε).hom (differentialsComplex.d_neg_two_neg_one t)).trans ?_
    rw [map_add, map_sub, toConormal_D hε _ (augmentation_δ_sub_δ _),
      toConormal_D hε _ (augmentation_δ_sub_δ _), toConormal_D hε _ (augmentation_δ_sub_δ _),
      ← map_sub, ← map_add]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    have h₀₀ : (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 1).hom t) =
        (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 0).hom t) := δ_δ (i := 0) (j := 0) le_rfl t
    have h₀₁ : (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 2).hom t) =
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 0).hom t) :=
      δ_δ (i := 0) (j := 1) (Fin.zero_le _) t
    have h₁₁ : (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 2).hom t) =
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 1).hom t) := δ_δ (i := 1) (j := 1) le_rfl t
    -- The value of a sum of elements of the kernel `J` is the sum of their values in `P_0`.
    change (P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 0).hom t) -
      (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 0).hom t) -
      ((P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 1).hom t) -
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 1).hom t)) +
      ((P.left.δ (n := 0) 0).hom ((P.left.δ (n := 1) 2).hom t) -
        (P.left.δ (n := 0) 1).hom ((P.left.δ (n := 1) 2).hom t)) = 0
    linear_combination -h₀₀ + h₀₁ - h₁₁

end Conormal

section ExtraDegeneracy

variable {P}
  (ed : ExtraDegeneracy (((whiskering _ _).obj (forget (CommAlgCat.{u} A))).obj P))

/-- The extra degeneracy, as a map between the underlying sets of the terms of `P`. -/
private def sElem (n : ℕ) : P.left _⦋n⦌ → P.left _⦋n + 1⦌ := ed.s n

private lemma δ_zero_sElem (n : ℕ) (x : P.left _⦋n⦌) :
    (P.left.δ 0).hom (sElem ed n x) = x :=
  congr($(ed.s_comp_δ₀ n) x)

private lemma δ_succ_sElem (n : ℕ) (i : Fin (n + 2)) (x : P.left _⦋n + 1⦌) :
    (P.left.δ i.succ).hom (sElem ed (n + 1) x) = sElem ed n ((P.left.δ i).hom x) :=
  congr($(ed.s_comp_δ n i) x)

private lemma δ_one_sElem_zero (x y : P.left _⦋0⦌) (h : P.augmentation _ x = P.augmentation _ y) :
    (P.left.δ (n := 0) 1).hom (sElem ed 0 x) = (P.left.δ (n := 0) 1).hom (sElem ed 0 y) :=
  (congr($(ed.s₀_comp_δ₁) x)).trans ((congrArg ed.s' h).trans (congr($(ed.s₀_comp_δ₁) y)).symm)

include ed in
/-- If the underlying augmented simplicial set of `P` has an extra degeneracy, then `P_0 → B` is
surjective. -/
lemma augmentation_surjective_of_extraDegeneracy :
    Function.Surjective (P.augmentation (op ⦋0⦌)) :=
  fun b ↦ ⟨ed.s' b, congr($(ed.s'_comp_ε) b)⟩

include ed in
/-- An element of the kernel of `P_0 → B` is `d₀ q` for some `q` with `d₁ q = 0`. -/
private lemma exists_δ_zero_eq (x : P.left _⦋0⦌) (hx : P.augmentation _ x = 0) :
    ∃ q : P.left _⦋1⦌, (P.left.δ (n := 0) 0).hom q = x ∧ (P.left.δ (n := 0) 1).hom q = 0 := by
  refine ⟨sElem ed 0 x - sElem ed 0 0, ?_, ?_⟩
  · rw [map_sub, δ_zero_sElem, δ_zero_sElem, sub_zero]
  · rw [map_sub, δ_one_sElem_zero ed x 0 (hx.trans (map_zero _).symm), sub_self]

variable {M : ModuleCat.{u} P.right} {k : P.differentialsComplex.X (-1) ⟶ M}
  (hk : P.differentialsComplex.d (-2) (-1) ≫ k = 0)

include hk in
private lemma apply_faces (t : P.left _⦋2⦌) :
    k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 0).hom t)) -
      k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 1).hom t)) +
        k.hom (differentialsComplex.D P 1 ((P.left.δ (n := 1) 2).hom t)) = 0 := by
  rw [← map_sub, ← map_add]
  exact (congrArg k.hom (differentialsComplex.d_neg_two_neg_one t)).symm.trans
    (ConcreteCategory.congr_hom hk (differentialsComplex.D P 2 t))

include ed hk in
/-- A linear map killing the image of the differential takes the same value on `1 ⊗ dq` and
`1 ⊗ dr` if `q` and `r` have the same faces. -/
private lemma apply_D_eq_of_δ_eq {q r : P.left _⦋1⦌}
    (h : ∀ i : Fin 2, (P.left.δ (n := 0) i).hom q = (P.left.δ (n := 0) i).hom r) :
    k.hom (differentialsComplex.D P 1 q) = k.hom (differentialsComplex.D P 1 r) := by
  have h' (i : Fin 2) : (P.left.δ (n := 1) i.succ).hom (sElem ed 1 q) =
      (P.left.δ (n := 1) i.succ).hom (sElem ed 1 r) := by
    rw [δ_succ_sElem, δ_succ_sElem, h]
  have hq := apply_faces hk (sElem ed 1 q)
  have hr := apply_faces hk (sElem ed 1 r)
  rw [δ_zero_sElem] at hq hr
  have h₁ := h' 0
  have h₂ := h' 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h₁ h₂
  rw [h₁, h₂] at hq
  exact sub_left_injective (add_right_cancel (hq.trans hr.symm))

include hk in
/-- A linear map killing the image of the differential vanishes on the differentials of degenerate
elements. -/
private lemma apply_D_σ (p : P.left _⦋0⦌) :
    k.hom (differentialsComplex.D P 1 ((P.left.σ (n := 0) 0).hom p)) = 0 := by
  have h := apply_faces hk ((P.left.σ (n := 1) 0).hom ((P.left.σ (n := 0) 0).hom p))
  have h₀ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 0).hom ((P.left.σ (n := 1) 0).hom x) = x :=
    congrArg (fun f ↦ f.hom x) (P.left.δ_comp_σ_self (i := (0 : Fin 2)))
  have h₁ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 1).hom ((P.left.σ (n := 1) 0).hom x) = x :=
    congrArg (fun f ↦ f.hom x) (P.left.δ_comp_σ_succ (i := (0 : Fin 2)))
  have h₂ (x : P.left _⦋1⦌) : (P.left.δ (n := 1) 2).hom ((P.left.σ (n := 1) 0).hom x) =
      (P.left.σ (n := 0) 0).hom ((P.left.δ (n := 0) 1).hom x) :=
    congrArg (fun f ↦ f.hom x) (P.left.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide))
  rwa [h₀, h₁, h₂, δ_σ, sub_self, zero_add] at h

include ed hk in
/-- The module `J/J²` is the cokernel of the differential into degree `-1`: a linear map `k` killing
the image of the differential sends the class of `x` in `J` to `k(1 ⊗ dq)`, for any `q` with
`d₀ q = x` and `d₁ q = 0`. -/
private lemma exists_toConormal_comp :
    ∃ l : ModuleCat.of P.right (P.extension hε).Cotangent ⟶ M, toConormal hε ≫ l = k := by
  let E := P.extension hε
  choose s hs₀ hs₁ using fun x : E.ker ↦ exists_δ_zero_eq ed x.val x.property
  let g₀ (x : E.ker) : M := k.hom (differentialsComplex.D P 1 (s x))
  -- The value of `k` on `1 ⊗ dq` depends only on the faces of `q`.
  have hg₀ (x : E.ker) (q : P.left _⦋1⦌) (h₀ : (P.left.δ (n := 0) 0).hom q = x.val)
      (h₁ : (P.left.δ (n := 0) 1).hom q = 0) :
      g₀ x = k.hom (differentialsComplex.D P 1 q) :=
    apply_D_eq_of_δ_eq ed hk (Fin.forall_fin_two.2
      ⟨(hs₀ x).trans h₀.symm, (hs₁ x).trans h₁.symm⟩)
  let : Module E.Ring M := Module.compHom M (algebraMap E.Ring P.right)
  have : IsScalarTower E.Ring P.right M := .of_compHom E.Ring P.right M
  have hadd (x y : E.ker) : g₀ (x + y) = g₀ x + g₀ y := by
    rw [hg₀ (x + y) (s x + s y) (by rw [map_add, hs₀, hs₀]; rfl)
      (by rw [map_add, hs₁, hs₁, add_zero]), differentialsComplex.D_add, map_add]
  have hsmul (p : E.Ring) (x : E.ker) : g₀ (p • x) = P.augmentation _ p • g₀ x := by
    have hεσ : P.augmentation _ ((P.left.σ (n := 0) 0).hom p) = P.augmentation _ p :=
      P.augmentation_map (SimplexCategory.σ 0).op p
    rw [hg₀ (p • x) ((P.left.σ (n := 0) 0).hom p * s x)
      (by rw [map_mul, hs₀]; exact congrArg (· * x.val) (δ_σ 0 p))
      (by rw [map_mul, hs₁, mul_zero])]
    refine (congrArg k.hom (differentialsComplex.D_mul P 1 _ _)).trans ?_
    rw [map_add, map_smul, map_smul]
    exact (congrArg₂ (· + ·) (congrArg (· • _) hεσ)
      ((congrArg (_ • ·) (apply_D_σ hk p)).trans (smul_zero _))).trans (add_zero _)
  let g : E.ker →ₗ[E.Ring] M := { toFun := g₀, map_add' := hadd, map_smul' := hsmul }
  have hg (x y : E.ker) : g (x * y) = 0 := by
    refine (hsmul x.val y).trans ?_
    rw [show P.augmentation _ x.val = 0 from x.property, zero_smul]
  let l : E.Cotangent →ₗ[P.right] M :=
    ((Ideal.Cotangent.lift g hg).comp
      E.cotangentEquivCotangentKer.toLinearMap).extendScalarsOfSurjective E.algebraMap_surjective
  refine ⟨ModuleCat.ofHom l, differentialsComplex.X_hom_ext (n := 1) fun q ↦ ?_⟩
  refine (congrArg l (toConormal_D hε q (augmentation_δ_sub_δ q))).trans ?_
  -- The element `q - σ₀ d₁ q` has faces `d₀ q - d₁ q` and `0`.
  refine (hg₀ ⟨_, augmentation_δ_sub_δ q⟩
    (q - (P.left.σ (n := 0) 0).hom ((P.left.δ (n := 0) 1).hom q))
    (by rw [map_sub, δ_σ]) (by rw [map_sub, δ_σ, sub_self])).trans ?_
  rw [differentialsComplex.D_sub, map_sub, apply_D_σ hk, sub_zero]

include ed in
private lemma epi_toConormal : Epi (toConormal hε) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  obtain ⟨q, hq₀, hq₁⟩ := exists_δ_zero_eq ed x hx
  refine ⟨differentialsComplex.D P 1 q, (toConormal_D hε q (augmentation_δ_sub_δ q)).trans
    (congrArg _ (Subtype.ext ?_))⟩
  exact (congrArg₂ (· - ·) hq₀ hq₁).trans (sub_zero x)

/-- The conormal module `J/J²` and the first homology of the naive cotangent complex compute the
cohomology in degree `-1`. -/
private def rightHomologyData : (P.differentialsComplex.sc' (-2) (-1) 0).RightHomologyData :=
  haveI := epi_toConormal hε ed
  let hp : IsColimit (CokernelCofork.ofπ (f := P.differentialsComplex.d (-2) (-1))
      (toConormal hε) (d_comp_toConormal hε)) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun _ hk ↦ (exists_toConormal_comp hε ed hk).choose)
      (fun _ hk ↦ (exists_toConormal_comp hε ed hk).choose_spec)
      fun _ hk _ hm ↦ (cancel_epi (toConormal hε)).1
        (hm.trans (exists_toConormal_comp hε ed hk).choose_spec.symm)
  let g' := hp.desc (CokernelCofork.ofπ _ (P.differentialsComplex.sc' (-2) (-1) 0).zero)
  have hg' : g' ≫ (cotangentSpaceIso hε).hom =
      ModuleCat.ofHom (P.extension hε).cotangentComplex := by
    rw [← cancel_epi (toConormal hε), ← d_comp_cotangentSpaceIso_hom, ← Category.assoc]
    exact congrArg (· ≫ _) (hp.fac _ WalkingParallelPair.one)
  have hg'_apply (x : (P.extension hε).Cotangent) (hx : g'.hom x = 0) :
      (P.extension hε).cotangentComplex x = 0 :=
    (ConcreteCategory.congr_hom hg' x).symm.trans
      ((congrArg (cotangentSpaceIso hε).hom.hom hx).trans (map_zero _))
  { Q := ModuleCat.of P.right (P.extension hε).Cotangent
    H := ModuleCat.of P.right (P.extension hε).H1Cotangent
    p := toConormal hε
    ι := ModuleCat.ofHom Extension.h1Cotangentι
    wp := d_comp_toConormal hε
    hp := hp
    wι := by
      rw [← cancel_mono (cotangentSpaceIso hε).hom, Category.assoc, zero_comp]
      refine (congrArg (_ ≫ ·) hg').trans ?_
      ext x
      exact x.property
    hι :=
      haveI : Mono (ModuleCat.ofHom (Extension.h1Cotangentι (P := P.extension hε))) :=
        (ModuleCat.mono_iff_injective _).2 Extension.h1Cotangentι_injective
      KernelFork.IsLimit.ofι' _ _ fun k hk ↦
        ⟨ModuleCat.ofHom (k.hom.codRestrict (LinearMap.ker (P.extension hε).cotangentComplex)
          fun x ↦ hg'_apply _ (ConcreteCategory.congr_hom hk x)), rfl⟩ }

/-- **Degree `-1` of the complex of differentials.** Let `P` be a simplicial `A`-algebra augmented
to `B` whose underlying augmented simplicial set has an extra degeneracy. Then the cohomology of the
complex of differentials of `P` in degree `-1` is the first homology of the naive cotangent complex
`J/J² → B ⊗_(P_0) Ω_(P_0/A)` of the presentation `P_0 → B` with kernel `J`. -/
def homologyNegOneIso : P.differentialsComplex.homology (-1) ≅
    ModuleCat.of P.right (P.extension hε).H1Cotangent :=
  P.differentialsComplex.homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (rightHomologyData hε ed).homologyIso

/-- The isomorphism `homologyNegOneIso` sends the class of a cocycle to its image in `J/J²`, so the
class of `∑ bᵢ ⊗ dqᵢ` goes to the class of `∑ bᵢ (d₀ qᵢ - d₁ qᵢ)`. -/
lemma homologyπ_comp_homologyNegOneIso_hom :
    P.differentialsComplex.homologyπ (-1) ≫ (homologyNegOneIso hε ed).hom ≫
        ModuleCat.ofHom Extension.h1Cotangentι =
      P.differentialsComplex.iCycles (-1) ≫ toConormal hε := by
  have h := (rightHomologyData hε ed).homologyIso_hom_comp_ι
  have h' := (rightHomologyData hε ed).pOpcycles_comp_opcyclesIso_hom
  refine (congrArg (P.differentialsComplex.homologyπ (-1) ≫ ·) ((Category.assoc ..).trans
    (congrArg ((P.differentialsComplex.homologyIsoSc' (-2) (-1) 0 _ _).hom ≫ ·) h))).trans ?_
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homology_π_ι_assoc,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  exact congrArg _ h'

end ExtraDegeneracy

end CategoryTheory.SimplicialObject.Augmented

namespace Algebra

open SimplicialObject.Augmented

namespace CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The augmentation `A[B] → B` of the standard resolution is surjective. -/
lemma resolutionAugmentation_zero_surjective :
    Function.Surjective (resolutionAugmentation A B 0) :=
  augmentation_surjective_of_extraDegeneracy
    (CommAlgCat.polynomialResolutionExtraDegeneracy.{u, u} A (.of A B))

instance formallySmooth_extension_resolution : FormallySmooth A
    ((resolution A B).extension (resolutionAugmentation_zero_surjective A B)).Ring :=
  inferInstanceAs (FormallySmooth A (MvPolynomial B A))

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- **The cohomology of the cotangent complex in degree `-1`** is the first homology of the naive
cotangent complex. -/
def homologyNegOneIso :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-1)).obj (CotangentComplex A B) ≅
      ModuleCat.of B (H1Cotangent A B) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).app (model A B) ≪≫
    SimplicialObject.Augmented.homologyNegOneIso (resolutionAugmentation_zero_surjective A B)
      (CommAlgCat.polynomialResolutionExtraDegeneracy.{u, u} A (.of A B)) ≪≫
    (Extension.equivH1CotangentOfFormallySmooth
      ((resolution A B).extension (resolutionAugmentation_zero_surjective A B))).toModuleIso

variable {A B} in
/-- **The conormal module.** If `A → B` is surjective with kernel `I`, then the cohomology of the
cotangent complex in degree `-1` is `I/I²`. In degree zero it vanishes
(`Algebra.CotangentComplex.isZero_homology_zero_of_surjective`). -/
def homologyNegOneIsoConormal (h : Function.Surjective (Algebra.ofId A B)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-1)).obj (CotangentComplex A B) ≅
      ModuleCat.of B (Extension.ofSurjective _ h).Cotangent :=
  haveI : FormallySmooth A (Extension.ofSurjective _ h).Ring :=
    inferInstanceAs (FormallySmooth A A)
  homologyNegOneIso A B ≪≫
    ((Extension.ofSurjective _ h).equivH1CotangentOfFormallySmooth.symm ≪≫ₗ
      (Extension.ofSurjective _ h).h1CotangentEquivOfSurjective Function.surjective_id).toModuleIso

end CotangentComplex

end Algebra
