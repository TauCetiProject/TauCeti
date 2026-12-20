/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import TauCeti.RingTheory.Spectrum.Maximal.Comap
public import TauCeti.RingTheory.Spectrum.Maximal.Localization
public import TauCeti.Topology.Algebra.Localization
public import TauCeti.Topology.Algebra.Ring.SectionsSubring.Basic

/-!
# Semilocal product decomposition of cofiltered limits of finite rings

Let `F : J ⥤ CommRingCat.{v}` be a cofiltered diagram of finite commutative rings with surjective
transitions, equipped with a compatible family of surjective homomorphisms `q : F ⟶ const J A₀`
into a base ring `A₀` whose kernels lie in the Jacobson radicals of the coordinate rings `F.obj j`.
Writing `T := TauCeti.SectionsSubring.commSectionsSubring F` (which is `RingCat.sectionsSubring`
for `F ⋙ forget₂ CommRingCat RingCat` typed as a `Subring (∀ j, F.obj j)`), this file proves the
semilocal topological decomposition of `T`:

* `TauCeti.SectionsSubring.baseMap`: the canonical projection `T →+* A₀` at a base index `j₀`
  (independent of `j₀`, `TauCeti.SectionsSubring.baseMap_eq_eval`), which is surjective
  (`TauCeti.SectionsSubring.baseMap_surjective`) with kernel contained in `Ideal.jacobson ⊥`
  (`TauCeti.SectionsSubring.ker_baseMap_le_jacobson`).
* `TauCeti.SectionsSubring.maximalSpectrumEquiv` and
  `TauCeti.SectionsSubring.quotientMaximalIdealEquiv`: pullback along `baseMap` identifies
  `MaximalSpectrum A₀` with `MaximalSpectrum T` (independently of `j₀`,
  `TauCeti.SectionsSubring.maximalSpectrumEquiv_eq`) and identifies all quotients by maximal
  ideals `T ⧸ M.asIdeal ≃+* A₀ ⧸ m.asIdeal`.
* `TauCeti.SectionsSubring.finite_maximalSpectrum`,
  `TauCeti.SectionsSubring.finite_quotient_maximalIdeal`, and
  `TauCeti.SectionsSubring.isOpen_maximalIdeal`: `T` is semilocal, and every maximal ideal is open
  with finite quotient when `F.obj j₀` is discrete.
* `TauCeti.SectionsSubring.residualIdempotent` and `TauCeti.SectionsSubring.limitLocalIdempotent`:
  the compatible tuple of local idempotents in `T` indexed by `MaximalSpectrum A₀` (and its
  `j₀`-independent reindexing by `MaximalSpectrum T`), forming a complete orthogonal family of
  idempotents (`TauCeti.SectionsSubring.completeOrthogonalIdempotents_residualIdempotent`).
* `TauCeti.SectionsSubring.localizationPiEquiv` and
  `TauCeti.SectionsSubring.localizationPiHomeomorph`: the canonical topological ring isomorphism
  `T ≃ₜ MaximalSpectrum.PiLocalization T`, where each factor `Localization.AtPrime m.asIdeal`
  carries Mathlib's `Localization.ringTopology` and is compact Hausdorff
  (`TauCeti.SectionsSubring.compactSpace_localizationAtPrime`,
  `TauCeti.SectionsSubring.t2Space_localizationAtPrime`).
* `TauCeti.SectionsSubring.residualCornerEquivLocalizationAtPrime` and
  `TauCeti.SectionsSubring.residualCornerHomeomorphLocalizationAtPrime`: multiplication by the
  residual idempotent identifies the corner ring
  `(isIdempotentElem_residualIdempotent ... m).Corner` topologically with the corresponding
  localization factor.

## References

* T. Gee and J. Newton, *Patching and the completed homology of locally symmetric spaces*,
  Definition 2.1.11 and Lemma 2.1.14, pp. 10–11. The topological product decomposition is proved
  directly for the inverse-limit topology, without asserting the source's stronger `J`-adic
  conclusion.
-/

public section

open CategoryTheory

namespace TauCeti.SectionsSubring

universe u v w

/-- The subring of compatible sections of a diagram `F : J ⥤ CommRingCat.{v}`, typed as a
`Subring (∀ j, F.obj j)` so that commutative-ring and product-topology instances resolve
directly. -/
abbrev commSectionsSubring {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) :
    Subring (∀ j, F.obj j) :=
  RingCat.sectionsSubring (F ⋙ forget₂ CommRingCat RingCat)

section BaseMap

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀)

/-- The canonical projection from `commSectionsSubring F` to `A₀` via evaluation at `j₀`. -/
def baseMap (j₀ : J) : commSectionsSubring F →+* A₀ :=
  (q.app j₀).hom.comp (eval (F ⋙ forget₂ CommRingCat RingCat) j₀)

@[simp]
theorem baseMap_apply (j₀ : J) (x : commSectionsSubring F) :
    baseMap F q j₀ x = (q.app j₀).hom (x.val j₀) := by
  rw [baseMap, RingHom.comp_apply, eval_apply]

variable [IsCofiltered J]

/-- In a cofiltered diagram, `baseMap F q j₀` agrees with evaluation at any other index `j`
composed with `q.app j`. -/
theorem baseMap_eq_eval (j₀ j : J) (x : commSectionsSubring F) :
    baseMap F q j₀ x = (q.app j).hom (x.val j) := by
  obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs j₀ j
  have hf := congrArg (fun h : F.obj k ⟶ A₀ ↦ h.hom (x.val k)) (q.naturality f)
  have hg := congrArg (fun h : F.obj k ⟶ A₀ ↦ h.hom (x.val k)) (q.naturality g)
  have hxf : (F.map f).hom (x.val k) = x.val j₀ := x.property f
  have hxg : (F.map g).hom (x.val k) = x.val j := x.property g
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
    CommRingCat.hom_comp, RingHom.comp_apply] at hf hg
  rw [baseMap_apply, ← hxf, hf, ← hg, hxg]

/-- For a cofiltered surjective system of finite rings, `baseMap F q j₀` is surjective whenever
`q.app j₀` is surjective. -/
theorem baseMap_surjective [∀ j, Finite (F.obj j)] (j₀ : J)
    (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
    (hq₀ : Function.Surjective (q.app j₀).hom) :
    Function.Surjective (baseMap F q j₀) := by
  have hfin : ∀ j, Finite ((F ⋙ forget₂ CommRingCat RingCat).obj j) :=
    fun j ↦ inferInstanceAs (Finite (F.obj j))
  exact hq₀.comp (@eval_surjective _ _ (F ⋙ forget₂ CommRingCat RingCat) _ hfin
    (fun {i j} g ↦ hs g) j₀)

/-- If every `q.app j` has kernel contained in the Jacobson radical of `F.obj j`, then
`RingHom.ker (baseMap F q j₀)` is contained in the Jacobson radical of the inverse limit. -/
theorem ker_baseMap_le_jacobson (j₀ : J)
    (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j))) :
    RingHom.ker (baseMap F q j₀) ≤
      Ideal.jacobson (⊥ : Ideal (commSectionsSubring F)) := by
  intro x hx
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro y
  refine (isUnit_iff (F ⋙ forget₂ CommRingCat RingCat)).mpr fun j ↦ ?_
  have hxj : x.val j ∈ RingHom.ker (q.app j).hom := by
    rw [RingHom.mem_ker, ← baseMap_eq_eval F q j₀ j x]
    exact hx
  have hy := Ring.mem_jacobson_iff.mp (Ideal.jacobson_bot (R := F.obj j) ▸ hr j hxj) (y.val j)
  simpa only [eval_apply, Subring.coe_add, Subring.coe_mul, OneMemClass.coe_one, Pi.add_apply,
    Pi.mul_apply, Pi.one_apply, add_comm (1 : F.obj j)] using hy

end BaseMap

section MaximalSpectrum

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀) [IsCofiltered J] [∀ j, Finite (F.obj j)]
  (j₀ : J) (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
  (hq₀ : Function.Surjective (q.app j₀).hom)
  (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j)))

/-- Pullback along `baseMap F q j₀` gives a bijection between `MaximalSpectrum A₀` and
`MaximalSpectrum` of the inverse-limit ring. -/
noncomputable def maximalSpectrumEquiv :
    MaximalSpectrum A₀ ≃ MaximalSpectrum (commSectionsSubring F) :=
  (baseMap F q j₀).maximalSpectrumComapEquiv (baseMap_surjective F q j₀ hs hq₀)
    (ker_baseMap_le_jacobson F q j₀ hr)

@[simp]
theorem maximalSpectrumEquiv_asIdeal (m : MaximalSpectrum A₀) :
    (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal = m.asIdeal.comap (baseMap F q j₀) := by
  rw [maximalSpectrumEquiv, RingHom.maximalSpectrumComapEquiv_apply_asIdeal]

/-- The bijection `maximalSpectrumEquiv` does not depend on the choice of base index `j₀`. -/
theorem maximalSpectrumEquiv_eq (j₁ : J) (hq₁ : Function.Surjective (q.app j₁).hom) :
    maximalSpectrumEquiv F q j₀ hs hq₀ hr = maximalSpectrumEquiv F q j₁ hs hq₁ hr :=
  Equiv.ext fun m ↦ MaximalSpectrum.ext <| Ideal.ext fun x ↦ by
    simp only [maximalSpectrumEquiv_asIdeal, Ideal.mem_comap, baseMap_eq_eval F q j₀ j₁,
      baseMap_apply]

include hs hq₀ hr in
/-- The inverse-limit ring has finite maximal spectrum. -/
theorem finite_maximalSpectrum : Finite (MaximalSpectrum (commSectionsSubring F)) := by
  have : Finite A₀ := Finite.of_surjective _ hq₀
  exact Finite.of_equiv _ (maximalSpectrumEquiv F q j₀ hs hq₀ hr)

/-- The quotient at `maximalSpectrumEquiv ... m` is canonically isomorphic to
`A₀ ⧸ m.asIdeal`. -/
noncomputable def quotientMaximalIdealEquiv (m : MaximalSpectrum A₀) :
    (commSectionsSubring F ⧸ (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal) ≃+*
      (A₀ ⧸ m.asIdeal) :=
  let φ := (Ideal.Quotient.mk m.asIdeal).comp (baseMap F q j₀)
  have hker : (maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal = RingHom.ker φ := by
    rw [maximalSpectrumEquiv_asIdeal]
    ext x
    simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  (Ideal.quotEquivOfEq hker).trans
    (φ.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (baseMap_surjective F q j₀ hs hq₀)))

@[simp]
theorem quotientMaximalIdealEquiv_mk (m : MaximalSpectrum A₀) (x : commSectionsSubring F) :
    quotientMaximalIdealEquiv F q j₀ hs hq₀ hr m (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk m.asIdeal (baseMap F q j₀ x) := by
  rw [quotientMaximalIdealEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

include hs hq₀ hr in
/-- Every quotient of the inverse-limit ring by a maximal ideal is finite. -/
theorem finite_quotient_maximalIdeal (M : MaximalSpectrum (commSectionsSubring F)) :
    Finite (commSectionsSubring F ⧸ M.asIdeal) := by
  have : Finite A₀ := Finite.of_surjective _ hq₀
  obtain ⟨m, rfl⟩ := (maximalSpectrumEquiv F q j₀ hs hq₀ hr).surjective M
  have : Finite (A₀ ⧸ m.asIdeal) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact Finite.of_equiv _ (quotientMaximalIdealEquiv F q j₀ hs hq₀ hr m).symm.toEquiv

include hs hq₀ hr in
/-- Every maximal ideal of the inverse-limit ring is open when `F.obj j₀` is discrete. -/
theorem isOpen_maximalIdeal [∀ j, TopologicalSpace (F.obj j)] [DiscreteTopology (F.obj j₀)]
    (M : MaximalSpectrum (commSectionsSubring F)) :
    IsOpen (M.asIdeal : Set (commSectionsSubring F)) := by
  obtain ⟨m, rfl⟩ := (maximalSpectrumEquiv F q j₀ hs hq₀ hr).surjective M
  have heq : ((maximalSpectrumEquiv F q j₀ hs hq₀ hr m).asIdeal : Set (commSectionsSubring F)) =
      ((Pi.evalRingHom (fun j ↦ F.obj j) j₀).comp (commSectionsSubring F).subtype) ⁻¹'
        ((q.app j₀).hom ⁻¹' (m.asIdeal : Set A₀)) := by
    rw [maximalSpectrumEquiv_asIdeal]
    ext x
    simp [baseMap_apply]
  rw [heq]
  exact (isOpen_discrete _).preimage ((continuous_apply j₀).comp continuous_subtypeVal)

end MaximalSpectrum

section ResidualIdempotent

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀) [∀ j, Finite (F.obj j)]
  (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
  (hq : ∀ j, Function.Surjective (q.app j).hom)

private noncomputable def residualIdempotentCoord (m : MaximalSpectrum A₀) (j : J) : F.obj j :=
  have : IsArtinianRing (F.obj j) := isArtinian_of_finite
  MaximalSpectrum.localIdempotent
    ⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩

include hs in
private theorem map_residualIdempotentCoord {i j : J} (g : i ⟶ j) (m : MaximalSpectrum A₀) :
    (F.map g).hom (residualIdempotentCoord F q hq m i) = residualIdempotentCoord F q hq m j := by
  have : IsArtinianRing (F.obj i) := isArtinian_of_finite
  have : IsArtinianRing (F.obj j) := isArtinian_of_finite
  have hnat : ((q.app j).hom.comp (F.map g).hom) = (q.app i).hom := by
    have h := q.naturality g
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
    simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom h
  have hcomap : (m.asIdeal.comap (q.app j).hom).comap (F.map g).hom =
      m.asIdeal.comap (q.app i).hom := by
    rw [Ideal.comap_comap, hnat]
  have hres := RingHom.map_localIdempotent_comap (F.map g).hom (hs g)
    ⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩
  have hm : (⟨(m.asIdeal.comap (q.app j).hom).comap (F.map g).hom,
      Ideal.comap_isMaximal_of_surjective _ (hs g)⟩ : MaximalSpectrum (F.obj i)) =
      ⟨m.asIdeal.comap (q.app i).hom, Ideal.comap_isMaximal_of_surjective _ (hq i)⟩ :=
    MaximalSpectrum.ext hcomap
  rw [residualIdempotentCoord, residualIdempotentCoord]
  dsimp only
  rw [← hm, hres]

/-- The compatible tuple of local idempotents in the inverse-limit ring corresponding to a
maximal ideal `m` of the finite base `A₀`. -/
noncomputable def residualIdempotent (m : MaximalSpectrum A₀) : commSectionsSubring F :=
  ⟨fun j ↦ residualIdempotentCoord F q hq m j, fun {_ _} g ↦
    map_residualIdempotentCoord F q hs hq g m⟩

/-- Each coordinate of `residualIdempotent F q hs hq m` is the local idempotent at the pullback
maximal ideal. -/
@[simp]
theorem val_residualIdempotent (m : MaximalSpectrum A₀) (j : J) :
    have : IsArtinianRing (F.obj j) := isArtinian_of_finite
    (residualIdempotent F q hs hq m).val j =
      MaximalSpectrum.localIdempotent
        ⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩ := by
  simp only [residualIdempotent, residualIdempotentCoord]

theorem eval_residualIdempotent (m : MaximalSpectrum A₀) (j : J) :
    have : IsArtinianRing (F.obj j) := isArtinian_of_finite
    eval (F ⋙ forget₂ CommRingCat RingCat) j (residualIdempotent F q hs hq m) =
      MaximalSpectrum.localIdempotent
        ⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩ := by
  rw [eval_apply, val_residualIdempotent]

/-- Any element of the inverse-limit ring whose evaluations agree with those of
`residualIdempotent` equals `residualIdempotent`. -/
theorem eq_residualIdempotent_of_eval {m : MaximalSpectrum A₀} {x : commSectionsSubring F}
    (hx : ∀ j, have : IsArtinianRing (F.obj j) := isArtinian_of_finite
      eval (F ⋙ forget₂ CommRingCat RingCat) j x =
        MaximalSpectrum.localIdempotent
          ⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩) :
    x = residualIdempotent F q hs hq m :=
  (ext_iff (F ⋙ forget₂ CommRingCat RingCat)).mpr fun j ↦ by
    have : IsArtinianRing (F.obj j) := isArtinian_of_finite
    rw [hx j, eval_residualIdempotent]

/-- Each `residualIdempotent` is an idempotent of the inverse-limit ring. -/
theorem isIdempotentElem_residualIdempotent (m : MaximalSpectrum A₀) :
    IsIdempotentElem (residualIdempotent F q hs hq m) := by
  rw [IsIdempotentElem, Subtype.ext_iff]
  funext j
  have : IsArtinianRing (F.obj j) := isArtinian_of_finite
  simp only [Subring.coe_mul, Pi.mul_apply, val_residualIdempotent]
  exact (MaximalSpectrum.isIdempotentElem_localIdempotent _).eq

/-- Distinct `residualIdempotent`s are orthogonal. -/
theorem residualIdempotent_mul_of_ne {m n : MaximalSpectrum A₀} (h : m ≠ n) :
    residualIdempotent F q hs hq m * residualIdempotent F q hs hq n = 0 := by
  rw [Subtype.ext_iff]
  funext j
  have : IsArtinianRing (F.obj j) := isArtinian_of_finite
  simp only [Subring.coe_mul, ZeroMemClass.coe_zero, Pi.mul_apply, Pi.zero_apply,
    val_residualIdempotent]
  have hne : (⟨m.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩ :
      MaximalSpectrum (F.obj j)) ≠
      ⟨n.asIdeal.comap (q.app j).hom, Ideal.comap_isMaximal_of_surjective _ (hq j)⟩ :=
    fun heq ↦ h <| MaximalSpectrum.ext <|
      (Ideal.comap_injective_of_surjective _ (hq j)) (congrArg MaximalSpectrum.asIdeal heq)
  exact MaximalSpectrum.localIdempotent_mul_of_ne hne

include hs hq in
/-- The `residualIdempotent`s indexed by `MaximalSpectrum A₀` sum to `1`. -/
theorem sum_residualIdempotent [Fintype (MaximalSpectrum A₀)]
    (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j))) :
    ∑ m : MaximalSpectrum A₀, residualIdempotent F q hs hq m = 1 := by
  rw [Subtype.ext_iff]
  funext j
  have : IsArtinianRing (F.obj j) := isArtinian_of_finite
  have : Fintype (MaximalSpectrum (F.obj j)) := Fintype.ofFinite _
  have hval : ((∑ m : MaximalSpectrum A₀, residualIdempotent F q hs hq m : commSectionsSubring F) :
      ∀ j, F.obj j) = ∑ m : MaximalSpectrum A₀, (residualIdempotent F q hs hq m).val :=
    map_sum (commSectionsSubring F).subtype (fun m ↦ residualIdempotent F q hs hq m) Finset.univ
  simp only [hval, Finset.sum_apply, OneMemClass.coe_one, Pi.one_apply]
  simp_rw [val_residualIdempotent]
  let e : MaximalSpectrum A₀ ≃ MaximalSpectrum (F.obj j) :=
    (q.app j).hom.maximalSpectrumComapEquiv (hq j) (hr j)
  refine (Fintype.sum_equiv e _ (fun n ↦ MaximalSpectrum.localIdempotent n) fun m ↦ ?_).trans
    MaximalSpectrum.sum_localIdempotent
  refine congrArg MaximalSpectrum.localIdempotent (MaximalSpectrum.ext ?_)
  exact (RingHom.maximalSpectrumComapEquiv_apply_asIdeal (q.app j).hom (hq j) (hr j) m).symm

/-- The `residualIdempotent`s form a complete orthogonal family of idempotents in the
inverse-limit ring. -/
theorem completeOrthogonalIdempotents_residualIdempotent [Fintype (MaximalSpectrum A₀)]
    (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j))) :
    CompleteOrthogonalIdempotents (residualIdempotent F q hs hq) where
  idem := isIdempotentElem_residualIdempotent F q hs hq
  ortho _ _ h := residualIdempotent_mul_of_ne F q hs hq h
  complete := sum_residualIdempotent F q hs hq hr

include hs hq in
/-- The residual idempotent at `m` does not lie in the pullback maximal ideal
`maximalSpectrumEquiv ... m`. -/
theorem residualIdempotent_notMem_maximalIdeal [IsCofiltered J] (j₀ : J)
    (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j)))
    (m : MaximalSpectrum A₀) :
    residualIdempotent F q hs hq m ∉ (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal := by
  have : IsArtinianRing (F.obj j₀) := isArtinian_of_finite
  have : Finite A₀ := Finite.of_surjective _ (hq j₀)
  have : IsArtinianRing A₀ := isArtinian_of_finite
  let q₀ : F.obj j₀ →+* A₀ := (q.app j₀).hom
  have hmap : q₀ (MaximalSpectrum.localIdempotent
      ⟨m.asIdeal.comap q₀, Ideal.comap_isMaximal_of_surjective _ (hq j₀)⟩) =
      MaximalSpectrum.localIdempotent m :=
    RingHom.map_localIdempotent_comap q₀ (hq j₀) m
  dsimp only [q₀] at hmap
  rw [maximalSpectrumEquiv_asIdeal, Ideal.mem_comap, baseMap, RingHom.comp_apply,
    eval_residualIdempotent, hmap]
  exact MaximalSpectrum.localIdempotent_notMem m

end ResidualIdempotent

section Decomposition

variable {J : Type u} [Category.{w} J] (F : J ⥤ CommRingCat.{v}) {A₀ : CommRingCat.{v}}
  (q : F ⟶ (Functor.const J).obj A₀) [IsCofiltered J] [∀ j, Finite (F.obj j)]
  (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom)
  (hq : ∀ j, Function.Surjective (q.app j).hom)
  (hr : ∀ j, RingHom.ker (q.app j).hom ≤ Ideal.jacobson (⊥ : Ideal (F.obj j)))

private noncomputable abbrev fintypeMaximalSpectrum :
    Fintype (MaximalSpectrum (commSectionsSubring F)) :=
  haveI := finite_maximalSpectrum F q (@IsCofiltered.nonempty J _ _).some hs (hq _) hr
  Fintype.ofFinite _

/-- The canonical local idempotent of `commSectionsSubring F` indexed directly by
`MaximalSpectrum (commSectionsSubring F)`, independent of the choice of base index. -/
noncomputable def limitLocalIdempotent
    (M : MaximalSpectrum (commSectionsSubring F)) : commSectionsSubring F :=
  let j₀ : J := (@IsCofiltered.nonempty J _ _).some
  residualIdempotent F q hs hq ((maximalSpectrumEquiv F q j₀ hs (hq j₀) hr).symm M)

/-- At `maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m`, `limitLocalIdempotent` agrees with
`residualIdempotent` for every base index `j₀`. -/
@[simp]
theorem limitLocalIdempotent_maximalSpectrumEquiv (j₀ : J) (m : MaximalSpectrum A₀) :
    limitLocalIdempotent F q hs hq hr (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m) =
      residualIdempotent F q hs hq m := by
  dsimp only [limitLocalIdempotent]
  rw [← maximalSpectrumEquiv_eq F q (@IsCofiltered.nonempty J _ _).some hs (hq _) hr j₀ (hq j₀)]
  exact congrArg (residualIdempotent F q hs hq)
    ((maximalSpectrumEquiv F q (@IsCofiltered.nonempty J _ _).some hs (hq _) hr).symm_apply_apply m)

/-- The `limitLocalIdempotent`s form a complete orthogonal family of idempotents in the
inverse-limit ring. -/
theorem completeOrthogonalIdempotents_limitLocalIdempotent
    [Fintype (MaximalSpectrum (commSectionsSubring F))] :
    CompleteOrthogonalIdempotents (limitLocalIdempotent F q hs hq hr) := by
  let j₀ : J := (@IsCofiltered.nonempty J _ _).some
  have : Finite A₀ := Finite.of_surjective _ (hq j₀)
  have : Fintype (MaximalSpectrum A₀) := Fintype.ofFinite _
  let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
  have hc := completeOrthogonalIdempotents_residualIdempotent F q hs hq hr
  refine ⟨⟨fun M ↦ hc.idem (e.symm M), fun M N hMN ↦ hc.ortho (e.symm.injective.ne hMN)⟩, ?_⟩
  simp only [limitLocalIdempotent]
  rw [Fintype.sum_equiv e.symm _ (residualIdempotent F q hs hq) fun _ ↦ rfl]
  exact hc.complete

/-- The idempotent `limitLocalIdempotent ... M` does not lie in `M.asIdeal`. -/
theorem limitLocalIdempotent_notMem (M : MaximalSpectrum (commSectionsSubring F)) :
    limitLocalIdempotent F q hs hq hr M ∉ M.asIdeal := by
  let j₀ : J := (@IsCofiltered.nonempty J _ _).some
  let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
  have h := residualIdempotent_notMem_maximalIdeal F q hs hq j₀ hr (e.symm M)
  simpa [limitLocalIdempotent, e] using h

/-- The canonical ring isomorphism between the inverse-limit ring and the product of its
localizations at all maximal ideals. -/
noncomputable def localizationPiEquiv :
    commSectionsSubring F ≃+* MaximalSpectrum.PiLocalization (commSectionsSubring F) :=
  letI := fintypeMaximalSpectrum F q hs hq hr
  ((completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq hr).toPiLocalizationEquiv
    (limitLocalIdempotent_notMem F q hs hq hr)).toRingEquiv

@[simp]
theorem localizationPiEquiv_apply (x : commSectionsSubring F)
    (m : MaximalSpectrum (commSectionsSubring F)) :
    localizationPiEquiv F q hs hq hr x m =
      algebraMap (commSectionsSubring F) (Localization.AtPrime m.asIdeal) x := by
  let := fintypeMaximalSpectrum F q hs hq hr
  rw [localizationPiEquiv, AlgEquiv.coe_toRingEquiv]
  exact CompleteOrthogonalIdempotents.toPiLocalizationEquiv_apply _ _ x m

/-- `localizationPiEquiv` is continuous when each localization factor carries Mathlib's
`Localization.ringTopology`. -/
theorem continuous_localizationPiEquiv [∀ j, TopologicalSpace (F.obj j)] :
    Continuous (localizationPiEquiv F q hs hq hr) := by
  refine continuous_pi fun m ↦ ?_
  have hfun : (fun x : commSectionsSubring F ↦ localizationPiEquiv F q hs hq hr x m) =
      algebraMap _ (Localization.AtPrime m.asIdeal) :=
    funext fun x ↦ localizationPiEquiv_apply F q hs hq hr x m
  rw [hfun]
  exact Localization.continuous_algebraMap m.asIdeal.primeCompl

/-- The inverse of `localizationPiEquiv` is continuous when each coordinate ring is a
topological ring and each localization carries `Localization.ringTopology`. -/
theorem continuous_localizationPiEquiv_symm [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    Continuous (localizationPiEquiv F q hs hq hr).symm := by
  let := fintypeMaximalSpectrum F q hs hq hr
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
    hr).continuous_toPiLocalizationEquiv_symm (limitLocalIdempotent_notMem F q hs hq hr)

/-- The canonical homeomorphism between the inverse-limit ring and the product of its
localizations at maximal ideals, each carrying `Localization.ringTopology`. -/
noncomputable def localizationPiHomeomorph [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] :
    commSectionsSubring F ≃ₜ MaximalSpectrum.PiLocalization (commSectionsSubring F) where
  toEquiv := (localizationPiEquiv F q hs hq hr).toEquiv
  continuous_toFun := continuous_localizationPiEquiv F q hs hq hr
  continuous_invFun := continuous_localizationPiEquiv_symm F q hs hq hr

@[simp]
theorem localizationPiHomeomorph_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] (x : commSectionsSubring F) :
    localizationPiHomeomorph F q hs hq hr x = localizationPiEquiv F q hs hq hr x := by
  rw [localizationPiHomeomorph]
  rfl

@[simp]
theorem localizationPiHomeomorph_symm_apply [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)]
    (y : MaximalSpectrum.PiLocalization (commSectionsSubring F)) :
    (localizationPiHomeomorph F q hs hq hr).symm y =
      (localizationPiEquiv F q hs hq hr).symm y := by
  rw [localizationPiHomeomorph]
  rfl

include hs hq hr in
/-- Each localization factor `Localization.AtPrime m.asIdeal` of the inverse-limit ring is compact
for `Localization.ringTopology` when the coordinate rings are compact Hausdorff with continuous
transition maps. -/
theorem compactSpace_localizationAtPrime [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] [∀ j, CompactSpace (F.obj j)] [∀ j, T2Space (F.obj j)]
    (hcont : ∀ {i j} (g : i ⟶ j), Continuous (F.map g).hom)
    (m : MaximalSpectrum (commSectionsSubring F)) :
    CompactSpace (Localization.AtPrime m.asIdeal) := by
  let := fintypeMaximalSpectrum F q hs hq hr
  have : CompactSpace (commSectionsSubring F) :=
    @compactSpace _ _ (F ⋙ forget₂ CommRingCat RingCat)
      (fun j ↦ inferInstanceAs (TopologicalSpace (F.obj j)))
      (fun j ↦ inferInstanceAs (CompactSpace (F.obj j)))
      (fun j ↦ inferInstanceAs (T2Space (F.obj j))) fun {_ _} g ↦ hcont g
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
    hr).toOrthogonalIdempotents.compactSpace_localizationAtPrime
    (limitLocalIdempotent_notMem F q hs hq hr) m

include hs hq hr in
/-- Each localization factor `Localization.AtPrime m.asIdeal` of the inverse-limit ring is
Hausdorff for `Localization.ringTopology` when the coordinate rings are Hausdorff topological
rings. -/
theorem t2Space_localizationAtPrime [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, IsTopologicalRing (F.obj j)] [∀ j, T2Space (F.obj j)]
    (m : MaximalSpectrum (commSectionsSubring F)) :
    T2Space (Localization.AtPrime m.asIdeal) := by
  let := fintypeMaximalSpectrum F q hs hq hr
  exact (completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
    hr).toOrthogonalIdempotents.t2Space_localizationAtPrime
    (limitLocalIdempotent_notMem F q hs hq hr) m

/-- Multiplication by the residual idempotent `residualIdempotent F q hs hq m` identifies the
corner ring `(isIdempotentElem_residualIdempotent F q hs hq m).Corner` with the localization
factor at `maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m`. -/
noncomputable def residualCornerEquivLocalizationAtPrime (j₀ : J) (m : MaximalSpectrum A₀) :
    (isIdempotentElem_residualIdempotent F q hs hq m).Corner ≃+*
      Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal :=
  letI := fintypeMaximalSpectrum F q hs hq hr
  let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
  let hc := completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq hr
  ((isIdempotentElem_residualIdempotent F q hs hq m).cornerEquiv (hc.idem (e m))
      (RingEquiv.refl (commSectionsSubring F))
      ((RingEquiv.refl_apply (commSectionsSubring F) _).trans
        (limitLocalIdempotent_maximalSpectrumEquiv F q hs hq hr j₀ m).symm)).trans
    (hc.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime
      (limitLocalIdempotent_notMem F q hs hq hr) (e m)).toRingEquiv

@[simp]
theorem residualCornerEquivLocalizationAtPrime_apply (j₀ : J) (m : MaximalSpectrum A₀)
    (y : (isIdempotentElem_residualIdempotent F q hs hq m).Corner) :
    residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m y =
      algebraMap (commSectionsSubring F)
        (Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal) y.val := by
  rw [residualCornerEquivLocalizationAtPrime, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime_apply,
    IsIdempotentElem.val_cornerEquiv_apply, RingEquiv.refl_apply]

@[simp]
theorem residualCornerEquivLocalizationAtPrime_symm_algebraMap (j₀ : J) (m : MaximalSpectrum A₀)
    (x : commSectionsSubring F) :
    (residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).symm
        (algebraMap (commSectionsSubring F)
          (Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal) x) =
      algebraMap (commSectionsSubring F)
        (isIdempotentElem_residualIdempotent F q hs hq m).Corner x := by
  apply (residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).injective
  rw [RingEquiv.apply_symm_apply, residualCornerEquivLocalizationAtPrime_apply,
    IsIdempotentElem.Corner.val_algebraMap, smul_eq_mul, map_mul]
  have h1 : algebraMap (commSectionsSubring F)
      (Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal)
      (residualIdempotent F q hs hq m) = 1 := by
    let := fintypeMaximalSpectrum F q hs hq hr
    let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
    have heq := (limitLocalIdempotent_maximalSpectrumEquiv F q hs hq hr j₀ m).symm
    have hunit : IsUnit (algebraMap (commSectionsSubring F)
        (Localization.AtPrime (e m).asIdeal) (limitLocalIdempotent F q hs hq hr (e m))) :=
      IsLocalization.map_units (Localization.AtPrime (e m).asIdeal)
        (⟨limitLocalIdempotent F q hs hq hr (e m),
          limitLocalIdempotent_notMem F q hs hq hr (e m)⟩ : (e m).asIdeal.primeCompl)
    have hidem : IsIdempotentElem (algebraMap (commSectionsSubring F)
        (Localization.AtPrime (e m).asIdeal) (limitLocalIdempotent F q hs hq hr (e m))) :=
      ((completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq hr).idem (e m)).map _
    rw [heq]
    exact hunit.mul_left_cancel (by rw [mul_one]; exact hidem)
  rw [h1, mul_one]

/-- The underlying element in `commSectionsSubring F` of
`(residualCornerEquivLocalizationAtPrime ...).symm (algebraMap _ _ x)` is
`x * residualIdempotent F q hs hq m`. -/
theorem val_residualCornerEquivLocalizationAtPrime_symm_algebraMap (j₀ : J)
    (m : MaximalSpectrum A₀) (x : commSectionsSubring F) :
    ((residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).symm
      (algebraMap (commSectionsSubring F)
        (Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal) x)).val =
      x * residualIdempotent F q hs hq m := by
  simp

/-- The inverse of `localizationPiEquiv` sums the lifted residual corner components over
`MaximalSpectrum A₀`. -/
theorem localizationPiEquiv_symm_apply [Fintype (MaximalSpectrum A₀)] (j₀ : J)
    (y : MaximalSpectrum.PiLocalization (commSectionsSubring F)) :
    (localizationPiEquiv F q hs hq hr).symm y =
      ∑ m : MaximalSpectrum A₀,
        ((residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).symm
          (y (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m))).val := by
  let := fintypeMaximalSpectrum F q hs hq hr
  let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
  have hsymm := (completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
    hr).toPiLocalizationEquiv_symm_apply (limitLocalIdempotent_notMem F q hs hq hr) y
  change ((completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
      hr).toPiLocalizationEquiv (limitLocalIdempotent_notMem F q hs hq hr)).symm y = _
  rw [hsymm]
  symm
  refine Fintype.sum_equiv e _ (fun M ↦
    (((completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq
      hr).toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime
      (limitLocalIdempotent_notMem F q hs hq hr) M).symm (y M)).val) fun m ↦ ?_
  rw [residualCornerEquivLocalizationAtPrime, RingEquiv.symm_trans_apply,
    IsIdempotentElem.val_cornerEquiv_symm_apply]
  exact congrArg Subtype.val rfl

/-- The equivalence `residualCornerEquivLocalizationAtPrime` is a homeomorphism when the coordinate
rings are topological rings and each localization carries `Localization.ringTopology`. -/
noncomputable def residualCornerHomeomorphLocalizationAtPrime
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (j₀ : J) (m : MaximalSpectrum A₀) :
    (isIdempotentElem_residualIdempotent F q hs hq m).Corner ≃ₜ
      Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal :=
  letI := fintypeMaximalSpectrum F q hs hq hr
  let e := maximalSpectrumEquiv F q j₀ hs (hq j₀) hr
  let hc := completeOrthogonalIdempotents_limitLocalIdempotent F q hs hq hr
  let heq := (RingEquiv.refl_apply (commSectionsSubring F)
      (residualIdempotent F q hs hq m)).trans
    (limitLocalIdempotent_maximalSpectrumEquiv F q hs hq hr j₀ m).symm
  { toEquiv := (residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).toEquiv
    continuous_toFun :=
      (hc.toOrthogonalIdempotents.continuous_cornerAlgEquivLocalizationAtPrime
        (limitLocalIdempotent_notMem F q hs hq hr) (e m)).comp
        ((isIdempotentElem_residualIdempotent F q hs hq m).continuous_cornerEquiv
          (hc.idem (e m)) (RingEquiv.refl (commSectionsSubring F)) heq continuous_id)
    continuous_invFun :=
      ((isIdempotentElem_residualIdempotent F q hs hq m).continuous_cornerEquiv_symm
          (hc.idem (e m)) (RingEquiv.refl (commSectionsSubring F)) heq continuous_id).comp
        (hc.toOrthogonalIdempotents.continuous_cornerAlgEquivLocalizationAtPrime_symm
          (limitLocalIdempotent_notMem F q hs hq hr) (e m)) }

@[simp]
theorem residualCornerHomeomorphLocalizationAtPrime_apply
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (j₀ : J) (m : MaximalSpectrum A₀)
    (y : (isIdempotentElem_residualIdempotent F q hs hq m).Corner) :
    residualCornerHomeomorphLocalizationAtPrime F q hs hq hr j₀ m y =
      residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m y := by
  rw [residualCornerHomeomorphLocalizationAtPrime]
  rfl

@[simp]
theorem residualCornerHomeomorphLocalizationAtPrime_symm_apply
    [∀ j, TopologicalSpace (F.obj j)] [∀ j, IsTopologicalRing (F.obj j)]
    (j₀ : J) (m : MaximalSpectrum A₀)
    (z : Localization.AtPrime (maximalSpectrumEquiv F q j₀ hs (hq j₀) hr m).asIdeal) :
    (residualCornerHomeomorphLocalizationAtPrime F q hs hq hr j₀ m).symm z =
      (residualCornerEquivLocalizationAtPrime F q hs hq hr j₀ m).symm z := by
  rw [residualCornerHomeomorphLocalizationAtPrime]
  rfl

end Decomposition

end TauCeti.SectionsSubring
