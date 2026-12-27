/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
public import TauCeti.RingTheory.Huber.Pair
import Mathlib.Topology.Algebra.Algebra
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The Huber pair of a finite algebra

Let `(A, A⁺)` be a Huber pair and `B` a commutative `A`-algebra, finite as an `A`-module and
carrying its natural topology (`IsModuleTopology A B`), so that `B` is a Huber ring
(`TauCeti.Huber.IsHuberRing.of_isModuleTopology`). The integral closure `B⁺` of the image of
`A⁺` in `B` is a ring of integral elements, which makes `(B, B⁺)` a Huber pair and
`A → B` a morphism of Huber pairs. Every `A`-algebra map from `B` to a Huber pair under `(A, A⁺)`
is a morphism of Huber pairs, so `(B, B⁺)` is the pair that finite étale geometry attaches to a
finite étale algebra. The plus ring is the integral closure of the image of `A⁺`, which need not
equal `B°`: already for `B = A` they differ when `A⁺ ≠ A°`.

No completeness, separatedness, noetherian or étaleness hypothesis is needed for the construction
and its universal property; completeness of `B` over a complete base is
`TauCeti.completeSpace_moduleTopology`, and separatedness over a Hausdorff base for projective `B`
is `TauCeti.t2Space_moduleTopology_of_projective`.

## Main definitions

* `TauCeti.Huber.Pair.finiteAlgebra`: the Huber pair `(B, B⁺)`, with `B⁺` the integral closure of
  the image of `A⁺`.
* `TauCeti.Huber.Pair.finiteAlgebra.algebraHom`: the morphism `(A, A⁺) → (B, B⁺)`.
* `TauCeti.Huber.Pair.finiteAlgebra.lift`: an `A`-algebra map `B → D` into a Huber pair `(D, D⁺)`
  under `(A, A⁺)`, as a morphism of Huber pairs.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale`: a morphism of Huber pairs `(A, A⁺) → (B, B⁺)` is finite
  étale if `A → B` is finite étale, `B` carries its natural `A`-module topology, and `B⁺` is the
  integral closure of the image of `A⁺`.

## Main results

* `TauCeti.Huber.Pair.finiteAlgebra_self`: the Huber pair of `A` itself is `(A, A⁺)`.
* `TauCeti.Huber.Pair.finiteAlgebra.homEquiv`: morphisms of Huber pairs `(B, B⁺) → (D, D⁺)` under
  `(A, A⁺)` are exactly the `A`-algebra maps `B → D`.
* `TauCeti.Huber.Pair.finiteAlgebra.isFiniteEtale_algebraHom`: for finite étale `B`, the structure
  morphism `(A, A⁺) → (B, B⁺)` is finite étale.
* `TauCeti.Huber.Pair.Hom.isFiniteEtale_iff_exists_eq_finiteAlgebra`: a morphism of Huber pairs is
  finite étale exactly when it is the structure morphism of the Huber pair of a finite étale
  algebra.
* `TauCeti.Huber.Pair.Hom.exists_hom_of_isModuleTopology`: let `φ : (A, A⁺) → (B, B⁺)` be a
  morphism of Huber pairs such that `B` carries its natural topology as an `A`-module and `B⁺` is
  integral over the image of `A⁺`. Then every ring map out of `B` that is compatible with morphisms
  of Huber pairs out of `(A, A⁺)` is itself a morphism of Huber pairs.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.exists_hom`: every ring map out of the target of a finite
  étale morphism of Huber pairs that is compatible with morphisms of Huber pairs out of the source
  is itself a morphism of Huber pairs.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.4, (1.4.2).
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.4, Remark 2.4.2, and §8.2, Definition 8.2.16.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §7, Definition 7.1(i).
-/

public section

namespace TauCeti.Huber.Pair

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

section Under

variable {S : Pair A} {B : Type*} [CommRing B] {D : Type*} [CommRing D] [TopologicalSpace D]
  [IsTopologicalRing D] [IsHuberRing D] {V : Pair D}

/-- If `χ : (A, A⁺) → (D, D⁺)` is a morphism of Huber pairs and the `A`-algebra `B` carries its
natural topology as an `A`-module, every ring map `ψ : B → D` that restricts to `χ` on `A` is
continuous. -/
theorem Hom.continuous_of_isModuleTopology [Algebra A B] [TopologicalSpace B]
    [IsModuleTopology A B] (χ : Hom S V) (ψ : B →+* D)
    (hψ : ψ.comp (algebraMap A B) = χ.toRingHom) : Continuous ψ := by
  let _ : Algebra A D := χ.toRingHom.toAlgebra
  have : ContinuousSMul A D := continuousSMul_of_algebraMap A D χ.continuous_toRingHom
  let f : B →ₐ[A] D := { ψ with commutes' := RingHom.congr_fun hψ }
  exact IsModuleTopology.continuous_of_linearMap f.toLinearMap

/-- If `χ : (A, A⁺) → (D, D⁺)` is a morphism of Huber pairs and `ψ ∘ g = χ` for ring maps
`g : A → B` and `ψ : B → D`, then `ψ` sends the elements of `B` that are integral over `g(A⁺)` into
`D⁺`, because `D⁺` is integrally closed in `D`. -/
theorem Hom.map_mem_plus_of_isIntegral (χ : Hom S V) {g : A →+* B} (ψ : B →+* D)
    (hψ : ψ.comp g = χ.toRingHom) {b : B} (hb : IsIntegral (S.plus.map g) b) : ψ b ∈ V.plus := by
  refine χ.mem_plus_of_isIntegral (hb.map_of_comp_eq (ψ.restrict _ _ ?_) ψ rfl)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (RingHom.congr_fun hψ a).symm⟩

end Under

section FiniteAlgebra

variable (S : Pair A) (B : Type*) [CommRing B] [Algebra A B] [Module.Finite A B]
  [TopologicalSpace B] [IsModuleTopology A B] [IsTopologicalRing B] [IsHuberRing B]

/-- **The Huber pair of a finite algebra.** For a Huber pair `(A, A⁺)` and a finite `A`-algebra
`B` with its natural topology, `(B, B⁺)` with `B⁺` the integral closure of the image of `A⁺`. -/
noncomputable def finiteAlgebra : Pair B where
  plus := (integralClosure (S.plus.map (algebraMap A B)) B).toSubring
  isRingOfIntegralElements :=
    { isOpen := isOpen_integralClosure_map_algebraMap S.isRingOfIntegralElements.isOpen
      isIntegrallyClosedIn := inferInstance
      le_powerBoundedSubring := Subring.integralClosure_subring_le_iff.mpr <| by
        rintro _ ⟨a, ha, rfl⟩
        exact mem_powerBoundedSubring.mpr <|
          (S.isRingOfIntegralElements.isPowerBounded_of_mem ha).algebraMap_of_isModuleTopology }

/-- The plus ring of `finiteAlgebra S B` is the integral closure of the image of `A⁺`. -/
@[simp]
theorem finiteAlgebra_plus :
    (S.finiteAlgebra B).plus = (integralClosure (S.plus.map (algebraMap A B)) B).toSubring :=
  (rfl)

/-- An element of `B` lies in the plus ring of `finiteAlgebra S B` iff it is integral over the
image of `A⁺`. -/
theorem mem_finiteAlgebra_plus {b : B} :
    b ∈ (S.finiteAlgebra B).plus ↔ IsIntegral (S.plus.map (algebraMap A B)) b :=
  Iff.rfl

/-- The structure morphism `(A, A⁺) → (B, B⁺)` of the Huber pair of a finite algebra. -/
noncomputable def finiteAlgebra.algebraHom : Hom S (S.finiteAlgebra B) where
  toRingHom := algebraMap A B
  continuous_toRingHom := continuous_algebraMap A B
  map_mem_plus a ha :=
    algebraMap_mem (integralClosure (S.plus.map (algebraMap A B)) B)
      ⟨algebraMap A B a, Subring.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- The underlying map of the structure morphism is `algebraMap A B`. -/
@[simp]
theorem finiteAlgebra.algebraHom_toRingHom :
    (finiteAlgebra.algebraHom S B).toRingHom = algebraMap A B :=
  (rfl)

/-- **The Huber pair of `A` itself is `(A, A⁺)`**: `A⁺` is integrally closed in `A`. -/
@[simp]
theorem finiteAlgebra_self : S.finiteAlgebra A = S := by
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  refine Pair.ext <| le_antisymm (Subring.integralClosure_subring_le_iff.mpr ?_)
    fun a ha ↦ (finiteAlgebra.algebraHom S A).map_mem_plus a ha
  rintro _ ⟨a, ha, rfl⟩
  exact ha

variable {S B} {D : Type*} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
  [IsHuberRing D] [Algebra A D] {V : Pair D}

/-- **The universal property of the Huber pair of a finite algebra.** If `χ : (A, A⁺) → (D, D⁺)`
is a morphism of Huber pairs with underlying map `algebraMap A D`, every `A`-algebra map `B → D`
is a morphism of Huber pairs `(B, B⁺) → (D, D⁺)`. It is continuous because `B` carries the natural
topology, and it carries `B⁺` into `D⁺` because `D⁺` is integrally closed in `D`. -/
noncomputable def finiteAlgebra.lift (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D)
    (f : B →ₐ[A] D) : Hom (S.finiteAlgebra B) V where
  toRingHom := f.toRingHom
  continuous_toRingHom :=
    χ.continuous_of_isModuleTopology f.toRingHom (f.comp_algebraMap.trans hχ.symm)
  map_mem_plus _ hb :=
    χ.map_mem_plus_of_isIntegral f.toRingHom (f.comp_algebraMap.trans hχ.symm) hb

/-- The underlying map of `finiteAlgebra.lift χ hχ f` is `f`. -/
@[simp]
theorem finiteAlgebra.lift_toRingHom (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D)
    (f : B →ₐ[A] D) : (finiteAlgebra.lift χ hχ f).toRingHom = f.toRingHom :=
  (rfl)

/-- `finiteAlgebra.lift χ hχ f` is a morphism under `(A, A⁺)`. -/
@[simp]
theorem finiteAlgebra.lift_comp_algebraHom (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D)
    (f : B →ₐ[A] D) : (finiteAlgebra.lift χ hχ f).comp (finiteAlgebra.algebraHom S B) = χ :=
  Hom.ext <| by
    rw [Hom.toRingHom_comp, finiteAlgebra.lift_toRingHom, finiteAlgebra.algebraHom_toRingHom, hχ]
    exact f.comp_algebraMap

/-- **Morphisms out of the Huber pair of a finite algebra.** Morphisms of Huber pairs
`(B, B⁺) → (D, D⁺)` under `(A, A⁺)` are exactly the `A`-algebra maps `B → D`. -/
noncomputable def finiteAlgebra.homEquiv (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D) :
    {ψ : Hom (S.finiteAlgebra B) V // ψ.comp (finiteAlgebra.algebraHom S B) = χ} ≃
      (B →ₐ[A] D) where
  toFun ψ :=
    { ψ.val.toRingHom with
      commutes' a := by
        have h := congrArg (fun g : Hom S V ↦ g.toRingHom a) ψ.property
        simpa [hχ] using h }
  invFun f := ⟨finiteAlgebra.lift χ hχ f, finiteAlgebra.lift_comp_algebraHom χ hχ f⟩
  left_inv ψ := Subtype.ext <| Hom.ext (rfl)
  right_inv f := AlgHom.ext fun _ ↦ (rfl)

/-- `finiteAlgebra.homEquiv` sends a morphism of Huber pairs to its underlying map. -/
@[simp]
theorem finiteAlgebra.homEquiv_apply (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D)
    (ψ : {ψ : Hom (S.finiteAlgebra B) V // ψ.comp (finiteAlgebra.algebraHom S B) = χ}) (b : B) :
    finiteAlgebra.homEquiv χ hχ ψ b = ψ.val.toRingHom b :=
  (rfl)

/-- The inverse of `finiteAlgebra.homEquiv` is `finiteAlgebra.lift`. -/
@[simp]
theorem finiteAlgebra.homEquiv_symm_apply (χ : Hom S V) (hχ : χ.toRingHom = algebraMap A D)
    (f : B →ₐ[A] D) :
    ((finiteAlgebra.homEquiv χ hχ).symm f).val = finiteAlgebra.lift χ hχ f :=
  (rfl)

end FiniteAlgebra

/-! ### Finite étale morphisms of Huber pairs -/

section FiniteEtale

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {S : Pair A} {T : Pair B}

/-- A morphism `φ : (A, A⁺) → (B, B⁺)` of Huber pairs is *finite étale* if `φ` makes `B` a finite
étale `A`-algebra, `B` carries the natural topology of a finite `A`-module, and `B⁺` is the
integral closure of `φ(A⁺)` in `B` (Kedlaya–Liu, Definition 8.2.16). The plus ring is part of the
condition: the integral closure of `φ(A⁺)` can be smaller than `B°`. -/
structure Hom.IsFiniteEtale (φ : Hom S T) : Prop where
  /-- `B` is a finite `A`-module. -/
  finite : φ.toRingHom.Finite
  /-- `B` is an étale `A`-algebra. -/
  etale : φ.toRingHom.Etale
  /-- `B` carries the natural topology of an `A`-module. -/
  isModuleTopology : letI := φ.toRingHom.toAlgebra; IsModuleTopology A B
  /-- `B⁺` is the integral closure of `φ(A⁺)` in `B`. -/
  plus_eq : T.plus = (integralClosure (S.plus.map φ.toRingHom) B).toSubring

/-- **For a finite étale algebra, the structure morphism of its Huber pair is finite étale.** -/
theorem finiteAlgebra.isFiniteEtale_algebraHom (S : Pair A) (B : Type*) [CommRing B]
    [Algebra A B] [Module.Finite A B] [Algebra.Etale A B] [TopologicalSpace B]
    [IsModuleTopology A B] [IsTopologicalRing B] [IsHuberRing B] :
    (finiteAlgebra.algebraHom S B).IsFiniteEtale where
  finite := RingHom.finite_algebraMap.mpr inferInstance
  etale := RingHom.etale_algebraMap.mpr inferInstance
  isModuleTopology := by
    rw [finiteAlgebra.algebraHom_toRingHom, _root_.toAlgebra_algebraMap]
    infer_instance
  plus_eq := (rfl)

/-- **Finite étale morphisms of Huber pairs are the structure morphisms of finite étale algebras**:
if `φ : (A, A⁺) → (B, B⁺)` is the structure map of an `A`-algebra `B`, then `φ` is finite étale if
and only if `B` is a finite étale `A`-algebra with its natural topology and `(B, B⁺)` is its Huber
pair `S.finiteAlgebra B`. -/
theorem Hom.isFiniteEtale_iff_exists_eq_finiteAlgebra [Algebra A B] {φ : Hom S T}
    (h : φ.toRingHom = algebraMap A B) :
    φ.IsFiniteEtale ↔ ∃ (_ : Module.Finite A B) (_ : Algebra.Etale A B) (_ : IsModuleTopology A B),
      T = S.finiteAlgebra B := by
  constructor
  · intro hφ
    have hfin : Module.Finite A B := RingHom.finite_algebraMap.mp (h ▸ hφ.finite)
    have htop : IsModuleTopology A B := by
      have := hφ.isModuleTopology
      rwa [h, _root_.toAlgebra_algebraMap] at this
    exact ⟨hfin, RingHom.etale_algebraMap.mp (h ▸ hφ.etale), htop,
      Pair.ext (by rw [finiteAlgebra_plus, hφ.plus_eq, h])⟩
  · rintro ⟨_, _, _, rfl⟩
    obtain rfl : φ = finiteAlgebra.algebraHom S B :=
      Hom.ext (h.trans (finiteAlgebra.algebraHom_toRingHom S B).symm)
    exact finiteAlgebra.isFiniteEtale_algebraHom S B

/-- **Ring maps out of an algebra with the module topology are morphisms of Huber pairs.** Let
`φ : (A, A⁺) → (B, B⁺)` be a morphism of Huber pairs such that `B` carries its natural topology as
an `A`-module and every element of `B⁺` is integral over `φ(A⁺)`. If `χ : (A, A⁺) → (D, D⁺)` is a
morphism of Huber pairs, every ring map `ψ : B → D` with `ψ ∘ φ = χ` is a morphism of Huber pairs
`(B, B⁺) → (D, D⁺)`. No finiteness of `B` is needed. -/
theorem Hom.exists_hom_of_isModuleTopology {φ : Hom S T}
    (htop : letI := φ.toRingHom.toAlgebra; IsModuleTopology A B)
    (hplus : ∀ b ∈ T.plus, IsIntegral (S.plus.map φ.toRingHom) b) {D : Type*} [CommRing D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D] {V : Pair D} (χ : Hom S V)
    (ψ : B →+* D) (hψ : ψ.comp φ.toRingHom = χ.toRingHom) :
    ∃ ψ' : Hom T V, ψ'.toRingHom = ψ :=
  letI := φ.toRingHom.toAlgebra
  haveI := htop
  ⟨⟨ψ, χ.continuous_of_isModuleTopology ψ hψ,
    fun b hb ↦ χ.map_mem_plus_of_isIntegral ψ hψ (hplus b hb)⟩, rfl⟩

/-- **Universal property of a finite étale morphism of Huber pairs.** If `φ : (A, A⁺) → (B, B⁺)` is
finite étale and `χ : (A, A⁺) → (D, D⁺)` is a morphism of Huber pairs, every ring map `ψ : B → D`
with `ψ ∘ φ = χ` is a morphism of Huber pairs `(B, B⁺) → (D, D⁺)`. -/
theorem Hom.IsFiniteEtale.exists_hom {φ : Hom S T} (hφ : φ.IsFiniteEtale) {D : Type*} [CommRing D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D] {V : Pair D} (χ : Hom S V)
    (ψ : B →+* D) (hψ : ψ.comp φ.toRingHom = χ.toRingHom) :
    ∃ ψ' : Hom T V, ψ'.toRingHom = ψ :=
  Hom.exists_hom_of_isModuleTopology hφ.isModuleTopology
    (fun b hb ↦ by rwa [hφ.plus_eq] at hb) χ ψ hψ

end FiniteEtale

end TauCeti.Huber.Pair

end
