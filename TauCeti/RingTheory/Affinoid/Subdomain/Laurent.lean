/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.PowerBounded
public import TauCeti.RingTheory.Affinoid.LaurentFraction.Basic
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic

import TauCeti.RingTheory.Affinoid.QuotientNorm

import TauCeti.RingTheory.Affinoid.Restricted.PointNorm

/-!
# Laurent domains of affinoid algebras

Let `A` be an affinoid algebra over a complete nonarchimedean field `K`, and let
`f = (f₁, …, f_r)` and `g = (g₁, …, g_s)` be families in `A`. The Laurent domain

`L(f, g⁻¹) = {x ∈ Sp A : |fᵢ(x)| ≤ 1 and |gⱼ(x)| ≥ 1 for all i, j}`

is a set of classical points, that is, of maximal ideals of `A`. This file proves the universal
property of the Laurent fraction algebra `A⟨f, g⁻¹⟩ = A⟨X, Y⟩ ⧸ (Xᵢ - fᵢ, gⱼ Yⱼ - 1)` in terms of
classical points: for an affinoid algebra `B` with a complete ultrametric algebra norm, a
`K`-algebra map `φ : A → B` factors through `A⟨f, g⁻¹⟩` if and only if the induced map
`Sp B → Sp A` takes values in `L(f, g⁻¹)`, and the factorisation is then unique. In particular
every classical point of `A⟨f, g⁻¹⟩` lies over a point of `L(f, g⁻¹)`. The structure map
represents this set as an affinoid subdomain (`LaurentFraction.isAffinoidSubdomainMap`), with
no norm or topology required on the test algebras in that universal property. This file also
handles intersections of Laurent domains and iterated Laurent presentations. Along a map
`φ : A → B` with dense image the Laurent inequalities of `B` can be replaced by those of nearby
images of elements of `A`, since changing a function by less than one in norm does not change
whether `|f(x)| ≤ 1` or `|f(x)| ≥ 1` at a classical point `x`.

The universal property is the point-free one of `TauCeti.LaurentFraction.existsUnique_algHom`
(each `φ fᵢ` is power-bounded, each `φ gⱼ` is a unit with power-bounded inverse), translated by
the pointwise descriptions of power-bounded elements
(`TauCeti.IsAffinoidAlgebra.isPowerBounded_iff_forall_pointNorm_le_one`) and of units with
power-bounded inverse (`TauCeti.IsAffinoidAlgebra.isUnit_and_isPowerBounded_inverse_iff`) in `B`.

## Main definitions

* `TauCeti.laurentDomain K f g`: the Laurent domain `L(f, g⁻¹) ⊆ Sp A`.

## Main results

* `TauCeti.laurentDomain_smul_one_sub_eq_basicOpen`: the clopen Zariski domain `D(e)` of an
  idempotent `e` is a Weierstrass domain.
* `TauCeti.laurentDomain_append`: concatenating two families of Laurent inequalities gives
  the intersection of their Laurent domains.
* `TauCeti.IsAffinoidSubdomainMap.image_laurentDomain`: under a map representing the first
  Laurent domain, the image of the second Laurent domain is the concatenated Laurent domain.
* `TauCeti.IsAffinoidAlgebra.preimage_maximalSpectrumComap_laurentDomain`: the inverse image of
  `L(f, g⁻¹)` under `Sp B → Sp A` is `L(φ f, (φ g)⁻¹)`.
* `TauCeti.IsAffinoidAlgebra.exists_laurentDomain_comp_eq_of_denseRange`: along a map with dense
  image, every Laurent domain of `Sp B` is cut out by images of elements of `A`.
* `TauCeti.IsAffinoidAlgebra.range_maximalSpectrumComap_subset_laurentDomain_iff`: `Sp B → Sp A`
  lands in `L(f, g⁻¹)` if and only if every `φ fᵢ` is power-bounded and every `φ gⱼ` is a unit
  with power-bounded inverse.
* `TauCeti.LaurentFraction.existsUnique_algHom_iff_range_subset`: the universal property of
  `A⟨f, g⁻¹⟩` in terms of classical points.
* `TauCeti.LaurentFraction.pointNorm_algebraMap_le_one` and
  `TauCeti.LaurentFraction.one_le_pointNorm_algebraMap`: `|fᵢ| ≤ 1` and `|gⱼ| ≥ 1` at every
  classical point of `A⟨f, g⁻¹⟩`.
* `TauCeti.LaurentFraction.isAffinoidSubdomainMap`: the Laurent fraction algebra represents
  the Laurent domain as an affinoid subdomain, including empty domains and nonreduced algebras.
* `TauCeti.LaurentFraction.isAffinoidSubdomainMap_iterate`: successively imposing Laurent
  inequalities represents the concatenated Laurent domain via the composite structure map.
* `TauCeti.LaurentFraction.maximalSpectrumComap_mem_laurentDomain`: the map
  `Sp A⟨f, g⁻¹⟩ → Sp A` takes values in `L(f, g⁻¹)`.
* `TauCeti.IsAffinoidSubdomainMap.surjective_restrictedLift`: the coordinate ring of the
  Weierstrass domain `{|fᵢ| ≤ 1}` is generated over `A` by the images of the `fᵢ`.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§7.2.2 and
  7.2.3.
-/

public section

namespace TauCeti

universe u

variable {K : Type*} [NontriviallyNormedField K]

section LaurentDomain

variable {A : Type*} [CommRing A] [Algebra K A] {r s : ℕ}

variable (K) in
/-- **The Laurent domain** `L(f, g⁻¹) = {x ∈ Sp A : |fᵢ(x)| ≤ 1, |gⱼ(x)| ≥ 1 for all i, j}` of
classical points of `A`, with absolute values computed by `TauCeti.pointNorm`. When `A` is affinoid,
maps factoring through the Laurent fraction algebra `A⟨f, g⁻¹⟩` are exactly those whose classical
points land in it (`TauCeti.LaurentFraction.existsUnique_algHom_iff_range_subset`). -/
def laurentDomain (f : Fin r → A) (g : Fin s → A) : Set (MaximalSpectrum A) :=
  {x | (∀ i, pointNorm K x (f i) ≤ 1) ∧ ∀ j, 1 ≤ pointNorm K x (g j)}

@[simp]
theorem mem_laurentDomain {f : Fin r → A} {g : Fin s → A} {x : MaximalSpectrum A} :
    x ∈ laurentDomain K f g ↔ (∀ i, pointNorm K x (f i) ≤ 1) ∧ ∀ j, 1 ≤ pointNorm K x (g j) :=
  Iff.rfl

/-- Concatenating Laurent inequalities takes the intersection of the two Laurent domains. -/
@[simp]
theorem laurentDomain_append {r' s' : ℕ} (f : Fin r → A) (g : Fin s → A)
    (f' : Fin r' → A) (g' : Fin s' → A) :
    laurentDomain K (Fin.append f f') (Fin.append g g') =
      laurentDomain K f g ∩ laurentDomain K f' g' := by
  ext x
  simp only [mem_laurentDomain, Set.mem_inter_iff, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]
  tauto

/-- **Clopen Zariski domains are Weierstrass domains.** For an idempotent `e` and `c ∈ K` with
`1 < ‖c‖`, the Weierstrass domain `{x ∈ Sp A : |c (1 - e)(x)| ≤ 1}` is `D(e)`. -/
theorem laurentDomain_smul_one_sub_eq_basicOpen {e : A} (he : IsIdempotentElem e) {c : K}
    (hc : 1 < ‖c‖) :
    laurentDomain K ![c • (1 - e)] ![] = MaximalSpectrum.basicOpen e := by
  ext x
  simp only [mem_laurentDomain, Fin.forall_fin_one, Matrix.cons_val_zero, IsEmpty.forall_iff,
    and_true, SetLike.mem_coe, MaximalSpectrum.mem_basicOpen]
  refine ⟨fun h hex ↦ ?_, fun hex ↦ ?_⟩
  · -- On the zero set of `e`, `c (1 - e)` takes the value `c`.
    have hsub : c • (1 - e) - algebraMap K A c ∈ x.asIdeal := by
      have : c • (1 - e) - algebraMap K A c = -(algebraMap K A c * e) := by
        rw [Algebra.smul_def]; ring
      exact this ▸ x.asIdeal.neg_mem (x.asIdeal.mul_mem_left _ hex)
    rw [pointNorm_eq_of_sub_mem hsub, pointNorm_algebraMap] at h
    linarith
  · -- Off the zero set of `e`, `1 - e` vanishes, since `e (1 - e) = 0`.
    have h1 : 1 - e ∈ x.asIdeal :=
      (x.isMaximal.isPrime.mem_or_mem (he.mul_one_sub_self ▸ x.asIdeal.zero_mem)).resolve_left hex
    rw [pointNorm_eq_of_sub_mem (g := 0) (by simpa using x.asIdeal.smul_of_tower_mem c h1),
      pointNorm_zero]
    exact zero_le_one

end LaurentDomain

variable [IsUltrametricDist K] [CompleteSpace K]

namespace IsAffinoidAlgebra

variable {A : Type*} [CommRing A] [Algebra K A] {r s : ℕ}

/-- **Inverse images of Laurent domains.** For a `K`-algebra map `φ : A → B` into an affinoid
algebra, the inverse image of `L(f, g⁻¹) ⊆ Sp A` under `Sp B → Sp A` is the Laurent domain
`L(φ f, (φ g)⁻¹)` of `B`. -/
@[simp]
theorem preimage_maximalSpectrumComap_laurentDomain {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (f : Fin r → A) (g : Fin s → A) :
    hB.maximalSpectrumComap φ ⁻¹' laurentDomain K f g = laurentDomain K (φ ∘ f) (φ ∘ g) := by
  ext x
  simp

/-- Changing a function by less than one at a classical point `x` changes neither whether
`|f(x)| ≤ 1` nor whether `1 ≤ |f(x)|`. -/
private theorem pointNorm_le_one_iff_and_one_le_pointNorm_iff {B : Type*} [CommRing B]
    [Algebra K B] (hB : IsAffinoidAlgebra K B)
    {x : MaximalSpectrum B} {a b : B} (h : pointNorm K x (a - b) < 1) :
    (pointNorm K x a ≤ 1 ↔ pointNorm K x b ≤ 1) ∧ (1 ≤ pointNorm K x a ↔ 1 ≤ pointNorm K x b) := by
  have hab : pointNorm K x a ≤ max (pointNorm K x b) (pointNorm K x (a - b)) := by
    simpa using hB.pointNorm_add_le x b (a - b)
  have hba : pointNorm K x b ≤ max (pointNorm K x a) (pointNorm K x (a - b)) := by
    have h := hB.pointNorm_add_le x a (b - a)
    rwa [add_sub_cancel, ← neg_sub, MaximalSpectrum.pointNorm_neg] at h
  constructor <;> constructor <;> intro hx <;> grind

variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

/-- **Laurent domains descend along maps with dense image.** Let `φ : A → B` be a `K`-algebra map
with dense image into an affinoid algebra with a complete ultrametric algebra norm. Every Laurent
domain `L(f, g⁻¹)` of `Sp B` is the Laurent domain `L(φ f', (φ g')⁻¹)` for families `f'`, `g'` in
`A` of the same lengths, that is, the inverse image of the Laurent domain `L(f', g'⁻¹)` of `Sp A`
(`TauCeti.IsAffinoidAlgebra.preimage_maximalSpectrumComap_laurentDomain`). -/
theorem exists_laurentDomain_comp_eq_of_denseRange (hB : IsAffinoidAlgebra K B) {φ : A →ₐ[K] B}
    (hφ : DenseRange φ) (f : Fin r → B) (g : Fin s → B) :
    ∃ (f' : Fin r → A) (g' : Fin s → A),
      laurentDomain K (φ ∘ f') (φ ∘ g') = laurentDomain K f g := by
  -- Approximate each function to within less than one in norm, hence at every classical point.
  have happrox (b : B) : ∃ a : A, ∀ x : MaximalSpectrum B, pointNorm K x (φ a - b) < 1 := by
    obtain ⟨a, ha⟩ := hφ.exists_dist_lt b one_pos
    exact ⟨a, fun x ↦ (hB.pointNorm_le_norm x _).trans_lt (by rwa [← dist_eq_norm, dist_comm])⟩
  choose f' hf' using fun i ↦ happrox (f i)
  choose g' hg' using fun j ↦ happrox (g j)
  refine ⟨f', g', Set.ext fun x ↦ ?_⟩
  simp only [mem_laurentDomain, Function.comp_apply]
  exact and_congr (forall_congr' fun i ↦ (hB.pointNorm_le_one_iff_and_one_le_pointNorm_iff
    (hf' i x)).1) (forall_congr' fun j ↦ (hB.pointNorm_le_one_iff_and_one_le_pointNorm_iff
    (hg' j x)).2)

/-- **Maps landing in a Laurent domain.** For a `K`-algebra map `φ : A → B` into an affinoid
algebra with a complete ultrametric algebra norm, the induced map `Sp B → Sp A` takes values in
the Laurent domain `L(f, g⁻¹)` if and only if every `φ fᵢ` is power-bounded and every `φ gⱼ` is a
unit of `B` with power-bounded inverse. -/
theorem range_maximalSpectrumComap_subset_laurentDomain_iff (hB : IsAffinoidAlgebra K B)
    (φ : A →ₐ[K] B) {f : Fin r → A} {g : Fin s → A} :
    Set.range (hB.maximalSpectrumComap φ) ⊆ laurentDomain K f g ↔
      (∀ i, Huber.IsPowerBounded (φ (f i))) ∧
        ∀ j, IsUnit (φ (g j)) ∧ Huber.IsPowerBounded (Ring.inverse (φ (g j))) := by
  simp_rw [hB.isUnit_and_isPowerBounded_inverse_iff, hB.isPowerBounded_iff_forall_pointNorm_le_one,
    Set.range_subset_iff, mem_laurentDomain, pointNorm_maximalSpectrumComap]
  exact ⟨fun h ↦ ⟨fun i y ↦ (h y).1 i, fun j y ↦ (h y).2 j⟩,
    fun ⟨hf, hg⟩ y ↦ ⟨fun i ↦ hf i y, fun j ↦ hg j y⟩⟩

end IsAffinoidAlgebra

namespace IsAffinoidSubdomainMap

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {r s r' s' : ℕ} {f : Fin r → A} {g : Fin s → A} {φ : A →ₐ[K] B}

/-- The image of the Laurent domain defined by a second family is the Laurent domain defined
by concatenating both families. This is a statement on classical points, with the first
Laurent domain represented by `φ`. -/
theorem image_laurentDomain (hφ : IsAffinoidSubdomainMap φ (laurentDomain K f g))
    (hA : IsAffinoidAlgebra K A) (f' : Fin r' → A) (g' : Fin s' → A) :
    hφ.isAffinoidAlgebra.maximalSpectrumComap φ ''
      laurentDomain K (φ ∘ f') (φ ∘ g') =
        laurentDomain K (Fin.append f f') (Fin.append g g') := by
  rw [laurentDomain_append]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hφ.range_maximalSpectrumComap_subset ⟨y, rfl⟩, ?_⟩
    simpa only [mem_laurentDomain, Function.comp_apply,
      IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] using hy
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨y, rfl⟩ := (hφ.range_maximalSpectrumComap hA).symm ▸ hx₁
    refine ⟨y, ?_, rfl⟩
    simpa only [mem_laurentDomain, Function.comp_apply,
      IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] using hx₂

end IsAffinoidSubdomainMap

namespace LaurentFraction

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
  (hA : IsAffinoidAlgebra K A) {r s : ℕ} {f : Fin r → A} {g : Fin s → A}
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  (hB : IsAffinoidAlgebra K B)

include hA hB in
/-- **The universal property of `A⟨f, g⁻¹⟩` in terms of classical points.** Let `A` and `B` be
affinoid algebras with complete ultrametric algebra norms. A `K`-algebra map `φ : A → B` extends to
a `K`-algebra map `A⟨f, g⁻¹⟩ → B` if and only if the induced map `Sp B → Sp A` takes values in the
Laurent domain `L(f, g⁻¹)`, and the extension is then unique. -/
theorem existsUnique_algHom_iff_range_subset (φ : A →ₐ[K] B) :
    (∃! ψ : LaurentFraction f g →ₐ[K] B, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      Set.range (hB.maximalSpectrumComap φ) ⊆ laurentDomain K f g := by
  rw [existsUnique_algHom hA hB, hB.range_maximalSpectrumComap_subset_laurentDomain_iff]

include hA in
/-- Each `fᵢ` has absolute value at most one at every classical point of `A⟨f, g⁻¹⟩`. -/
theorem pointNorm_algebraMap_le_one (x : MaximalSpectrum (LaurentFraction f g)) (i : Fin r) :
    pointNorm K x (algebraMap A (LaurentFraction f g) (f i)) ≤ 1 :=
  mk_X_castAdd (g := g) i ▸ hA.pointNorm_quotientMk_X_le_one x _

include hA in
/-- Each `gⱼ` has absolute value at least one at every classical point of `A⟨f, g⁻¹⟩`. -/
theorem one_le_pointNorm_algebraMap (x : MaximalSpectrum (LaurentFraction f g)) (j : Fin s) :
    1 ≤ pointNorm K x (algebraMap A (LaurentFraction f g) (g j)) := by
  -- `|gⱼ(x)| · |gⱼ⁻¹(x)| = 1` with `|gⱼ⁻¹(x)| ≤ 1`.
  have h := congrArg (pointNorm K x) (algebraMap_mul_inverse_algebraMap (f := f) (g := g) j)
  rw [(isAffinoidAlgebra hA f g).pointNorm_mul, pointNorm_one] at h
  exact h.ge.trans (mul_le_of_le_one_right (pointNorm_nonneg _)
    (mk_X_natAdd (f := f) j ▸ hA.pointNorm_quotientMk_X_le_one x _))

include hA in
/-- Every classical point of `A⟨f, g⁻¹⟩` lies over a point of the Laurent domain `L(f, g⁻¹)`. -/
theorem maximalSpectrumComap_mem_laurentDomain (x : MaximalSpectrum (LaurentFraction f g)) :
    (isAffinoidAlgebra hA f g).maximalSpectrumComap (IsScalarTower.toAlgHom K A _) x ∈
      laurentDomain K f g := by
  simp only [mem_laurentDomain, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap,
    IsScalarTower.coe_toAlgHom']
  exact ⟨pointNorm_algebraMap_le_one hA x, one_le_pointNorm_algebraMap hA x⟩

include hA in
/-- **Laurent domains are affinoid subdomains.** The structure map
`A → A⟨f, g⁻¹⟩` represents `L(f, g⁻¹)` among all affinoid test algebras, without choosing
norms on those test algebras. No unit-ideal condition on `f` and `g` is required. -/
theorem isAffinoidSubdomainMap :
    IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A (LaurentFraction f g))
      (laurentDomain K f g) where
  isAffinoidAlgebra := isAffinoidAlgebra hA f g
  range_maximalSpectrumComap_subset :=
    Set.range_subset_iff.mpr (maximalSpectrumComap_mem_laurentDomain hA)
  existsUnique_algHom {C} _ _ hC ψ hψ := by
    -- The predicate is algebraic; equip the test algebra with a residue norm only here.
    let := hC.residueNormedCommRing
    let := hC.residueNormedAlgebra
    have := hC.isUltrametricDist_residueNormedCommRing
    have := hC.completeSpace_residueNormedCommRing
    obtain ⟨χ, hχ, huniq⟩ := (existsUnique_algHom_iff_range_subset hA hC ψ).mpr hψ
    exact ⟨χ, AlgHom.ext hχ, fun θ hθ ↦ huniq θ (AlgHom.congr_fun hθ)⟩

section Iterate

variable {A B : Type u} [CommRing A] [Algebra K A]
  [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  {r s r' s' : ℕ} {f : Fin r → A} {g : Fin s → A} {φ : A →ₐ[K] B}

/-- Successively imposing Laurent inequalities represents the concatenated Laurent domain,
compatibly with the composite structure map from `A`. -/
theorem isAffinoidSubdomainMap_iterate
    (hφ : IsAffinoidSubdomainMap φ (laurentDomain K f g)) (hA : IsAffinoidAlgebra K A)
    (f' : Fin r' → A) (g' : Fin s' → A) :
    IsAffinoidSubdomainMap
      ((IsScalarTower.toAlgHom K B (LaurentFraction (φ ∘ f') (φ ∘ g'))).comp φ)
      (laurentDomain K (Fin.append f f') (Fin.append g g')) := by
  rw [← hφ.image_laurentDomain hA f' g']
  exact hφ.comp hA (isAffinoidSubdomainMap hφ.isAffinoidAlgebra)

end Iterate

end LaurentFraction

namespace IsAffinoidSubdomainMap

variable {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] {W : Type u} [NormedCommRing W] [NormedAlgebra K W] [IsUltrametricDist W]
  [CompleteSpace W] {k : ℕ} {f : Fin k → A} {ι : A →ₐ[K] W}

/-- **Weierstrass domains are generated by their defining functions.** Let `ι : A → W` represent
the Weierstrass domain `{x ∈ Sp A : |f₁(x)|, …, |fₖ(x)| ≤ 1}`, for affinoid algebras `A` and `W`
with complete ultrametric algebra norms. Then the extension `A⟨X₁, …, Xₖ⟩ → W` of `ι` sending
`Xᵢ` to `ι fᵢ` is surjective: it is the quotient map onto the Weierstrass fraction algebra
`A⟨f⟩ = A⟨X⟩ ⧸ (Xᵢ - fᵢ)` followed by the isomorphism `A⟨f⟩ ≃ W` (`algEquiv`). -/
theorem surjective_restrictedLift (hA : IsAffinoidAlgebra K A)
    (h : IsAffinoidSubdomainMap ι (laurentDomain K f ![]))
    (hf : ∀ i, Huber.IsPowerBounded (ι (f i))) :
    Function.Surjective (hA.restrictedLift h.isAffinoidAlgebra ι hf) := by
  let e := (LaurentFraction.isAffinoidSubdomainMap (g := (![] : Fin 0 → A)) hA).algEquiv h
  rw [LaurentFraction.restrictedLift_eq_comp_mkₐ hA h.isAffinoidAlgebra hf e.toAlgHom
    (algEquiv_apply _ h)]
  exact e.surjective.comp Ideal.Quotient.mk_surjective

end IsAffinoidSubdomainMap

end TauCeti
