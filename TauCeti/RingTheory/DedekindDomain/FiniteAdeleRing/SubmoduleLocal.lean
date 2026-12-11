/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Pi.Index
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Submodules of finite index of `Ô^ι`, place by place

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles, which is the
product of the integers `𝒪_v` of the completions of `K` at the height one primes `v` of `R`
(`IsDedekindDomain.FiniteAdeleRing.integralAdelesEquivPi`), and `ι` any type. The local image
`M_v ≤ 𝒪_v^ι` of an `Ô`-submodule `M` of `Ô^ι` is its image under the projection to the place
`v`.

A submodule `M` of finite index of `Ô^ι` contains `g • Ô^ι` for an integral adele `g` that is a
unit of the finite adeles
(`IsDedekindDomain.FiniteAdeleRing.exists_isUnit_coe_and_forall_smul_mem`). The coordinates of
`g` are units of `𝒪_v` outside a finite set `S` of places, so `M`, read in `∀ v, 𝒪_v^ι`, contains
every family vanishing at the places of `S` (`Submodule.mem_of_forall_smul_mem_of_surjective_off`).
Hence `M` is the product of its local images, which are `⊤` at almost all places
(`Submodule.piRing_component_eq`). So `M ↦ (M_v)_v` is a bijection from the submodules of finite
index of `Ô^ι` onto the families of submodules of finite index `M_v ≤ 𝒪_v^ι` that are `⊤` at
almost all places, and `[Ô^ι : M] = ∏_v [𝒪_v^ι : M_v]`, the product over any finite set of places
outside which `M_v = ⊤` (`TauCeti.cardQuot_piRing`, with
`Submodule.cardQuot_comap_of_surjective` for the passage from `Ô^ι` to `∀ v, 𝒪_v^ι`). Over a
finite product of rings the same decomposition is `Ideal.piOrderIso` for ideals and
`Submodule.piEquivOfScalarAction` for modules.

## Main definitions

* `Submodule.localSubmodule`: the image `M_v ≤ 𝒪_v^ι` of an `Ô`-submodule
  `M` of `Ô^ι` at the place `v`.
* `IsDedekindDomain.FiniteAdeleRing.finiteIndexSubmoduleEquiv`: the bijection `M ↦ (M_v)_v` from
  the submodules of finite index of `Ô^ι` onto the families of submodules of finite index of the
  `𝒪_v^ι` that are `⊤` at almost all places.

## Main results

* `Submodule.mem_localSubmodule`, `Submodule.localSubmodule_le_iff`: the local image consists of
  the images at `v` of the elements of `M`, and it lies in `Q` exactly when all of these do.
* `IsDedekindDomain.FiniteAdeleRing.mem_iff_forall_mem_localSubmodule`: a submodule of finite
  index of `Ô^ι` consists of the vectors whose image at every place lies in the local image.
* `IsDedekindDomain.FiniteAdeleRing.finite_setOf_localSubmodule_ne_top`: the local images of a
  submodule of finite index are `⊤` at almost all places.
* `IsDedekindDomain.FiniteAdeleRing.cardQuot_eq_prod_cardQuot_localSubmodule`,
  `IsDedekindDomain.FiniteAdeleRing.cardQuot_finiteIndexSubmoduleEquiv_symm_apply`: the index of
  a submodule of finite index is the product of the indices of its local images, over any finite
  set of places outside which they are `⊤`.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*}

variable (K ι) in
/-- The coordinatewise map `Ô^ι → ∀ v, 𝒪_v^ι`, semilinear over `integralAdelesEquivPi K`. -/
private noncomputable def toPlaces :
    (ι → integralAdeles R K) →ₛₗ[(integralAdelesEquivPi (R := R) K).toRingHom]
      ∀ v : HeightOneSpectrum R, ι → v.adicCompletionIntegers K where
  toFun x v k := integralProj K v (x k)
  map_add' x y := by funext v k; simp
  map_smul' c x := by funext v k; simp

/-- The coordinates of `toPlaces K ι x` at `v` are the integral projections of those of `x`. -/
private theorem toPlaces_apply (x : ι → integralAdeles R K) (v : HeightOneSpectrum R) (k : ι) :
    toPlaces K ι x v k = integralProj K v (x k) :=
  (rfl)

variable (K ι) in
/-- The inverse of `toPlaces`, semilinear over `(integralAdelesEquivPi K).symm`. -/
private noncomputable def ofPlaces :
    (∀ v : HeightOneSpectrum R, ι → v.adicCompletionIntegers K)
      →ₛₗ[(integralAdelesEquivPi (R := R) K).symm.toRingHom] (ι → integralAdeles R K) where
  toFun y k := (integralAdelesEquivPi K).symm fun v ↦ y v k
  map_add' y z := by funext k; exact map_add (integralAdelesEquivPi (R := R) K).symm _ _
  map_smul' c y := by funext k; exact map_mul (integralAdelesEquivPi (R := R) K).symm _ _

/-- The `k`-th coordinate of `ofPlaces K ι y` assembles the `k`-th coordinates of the `y v`. -/
private theorem ofPlaces_apply (y : ∀ v : HeightOneSpectrum R, ι → v.adicCompletionIntegers K)
    (k : ι) : ofPlaces K ι y k = (integralAdelesEquivPi K).symm fun v ↦ y v k :=
  (rfl)

/-- `ofPlaces K ι` is a left inverse of `toPlaces K ι`. -/
private theorem ofPlaces_toPlaces (x : ι → integralAdeles R K) :
    ofPlaces K ι (toPlaces K ι x) = x := by
  funext k
  simp_rw [ofPlaces_apply, toPlaces_apply, ← integralAdelesEquivPi_apply]
  exact (integralAdelesEquivPi K).symm_apply_apply (x k)

/-- `ofPlaces K ι` is a right inverse of `toPlaces K ι`. -/
private theorem toPlaces_ofPlaces
    (y : ∀ v : HeightOneSpectrum R, ι → v.adicCompletionIntegers K) :
    toPlaces K ι (ofPlaces K ι y) = y := by
  funext v k
  rw [toPlaces_apply, ofPlaces_apply, integralProj_integralAdelesEquivPi_symm]

/-- The image `M_v ≤ 𝒪_v^ι` at the place `v` of an `Ô`-submodule `M` of `Ô^ι`, under the
coordinatewise projection `Ô → 𝒪_v`. -/
noncomputable def _root_.Submodule.localSubmodule
    (M : Submodule (integralAdeles R K) (ι → integralAdeles R K)) (v : HeightOneSpectrum R) :
    Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) :=
  (M.comap (ofPlaces K ι)).component v

/-- The local image `M_v` consists of the images at `v` of the elements of `M`. -/
@[simp]
theorem _root_.Submodule.mem_localSubmodule
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)}
    {v : HeightOneSpectrum R} {y : ι → v.adicCompletionIntegers K} :
    y ∈ M.localSubmodule v ↔ ∃ x ∈ M, (fun k ↦ integralProj K v (x k)) = y := by
  simp only [Submodule.localSubmodule, Submodule.mem_component, Submodule.mem_comap]
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨_, hz, ?_⟩, fun ⟨x, hx, hxy⟩ ↦
    ⟨toPlaces K ι x, by rwa [ofPlaces_toPlaces], hxy⟩⟩
  funext k
  rw [← hzy, ← toPlaces_apply, toPlaces_ofPlaces]

/-- The local image `M_v` lies in `Q` exactly when the image at `v` of every element of `M` lies
in `Q`. -/
theorem _root_.Submodule.localSubmodule_le_iff
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)}
    {v : HeightOneSpectrum R} {Q : Submodule (v.adicCompletionIntegers K)
      (ι → v.adicCompletionIntegers K)} :
    M.localSubmodule v ≤ Q ↔ ∀ x ∈ M, (fun k ↦ integralProj K v (x k)) ∈ Q := by
  refine ⟨fun h x hx ↦ h (Submodule.mem_localSubmodule.2 ⟨x, hx, rfl⟩), fun h y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_localSubmodule.1 hy
  exact h x hx

/-- The local images of `⊤` are `⊤`. -/
@[simp]
theorem _root_.Submodule.localSubmodule_top (v : HeightOneSpectrum R) :
    (⊤ : Submodule (integralAdeles R K) (ι → integralAdeles R K)).localSubmodule v = ⊤ := by
  rw [Submodule.localSubmodule, Submodule.comap_top, TauCeti.component_top]

/-- Taking the local image at a place is monotone. -/
theorem _root_.Submodule.localSubmodule_monotone (v : HeightOneSpectrum R) :
    Monotone fun M : Submodule (integralAdeles R K) (ι → integralAdeles R K) ↦
      M.localSubmodule v :=
  fun _ _ h ↦ TauCeti.component_monotone (Submodule.comap_mono h) v

/-- A submodule of finite index of `Ô^ι`, read in `∀ v, 𝒪_v^ι`, contains every family vanishing
at the places of some finite set. -/
private theorem exists_finset_forall_mem_comap_ofPlaces
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum R), ∀ y, (∀ v ∈ S, y v = 0) → y ∈ M.comap (ofPlaces K ι) := by
  obtain ⟨g, hg, hgM⟩ := exists_isUnit_coe_and_forall_smul_mem hM
  -- A unit of the finite adeles has valuation `1`, so is a unit of `𝒪_v`, at almost all places.
  let S := (Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 hg).2).toFinset
  refine ⟨S, fun y hy ↦ Submodule.mem_of_forall_smul_mem_of_surjective_off _
    (a := integralAdelesEquivPi K g) (S := S) (fun v hv ↦ (IsUnit.smul_bijective ?_).surjective)
    (fun y ↦ ?_) hy⟩
  · rw [integralAdelesEquivPi_apply, adicCompletionIntegers.isUnit_iff_valued_eq_one,
      coe_integralProj_apply]
    simpa [S] using hv
  · rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
    simpa using hgM (ofPlaces K ι y)

/-- Read in `∀ v, 𝒪_v^ι`, a submodule of finite index of `Ô^ι` is the product of its local
images. -/
private theorem comap_toPlaces_piRing_localSubmodule
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0) :
    (TauCeti.piRing M.localSubmodule).comap (toPlaces K ι) = M := by
  obtain ⟨S, hS⟩ := exists_finset_forall_mem_comap_ofPlaces hM
  -- By definition, the local images are the components of `M` read in `∀ v, 𝒪_v^ι`.
  have h_eq : M.localSubmodule = (M.comap (ofPlaces K ι)).component := rfl
  rw [h_eq, Submodule.piRing_component_eq _ S hS,
    Submodule.comap_comap_of_leftInverse ofPlaces_toPlaces]

/-- `toPlaces K ι` is surjective, so preimages under it keep the index of a submodule
(`Submodule.cardQuot_comap_of_surjective`). -/
private theorem toPlaces_surjective : Function.Surjective (toPlaces (R := R) K ι) :=
  fun y ↦ ⟨ofPlaces K ι y, toPlaces_ofPlaces y⟩

/-- A submodule `M` of finite index of `Ô^ι` consists of the vectors whose image at every place
`v` lies in the local image `M_v`. -/
theorem mem_iff_forall_mem_localSubmodule
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0)
    {x : ι → integralAdeles R K} :
    x ∈ M ↔ ∀ v, (fun k ↦ integralProj K v (x k)) ∈ M.localSubmodule v := by
  rw [← SetLike.ext_iff.1 (comap_toPlaces_piRing_localSubmodule hM) x, Submodule.mem_comap,
    TauCeti.mem_piRing]
  -- The `v`-component of `toPlaces K ι x` is `fun k ↦ integralProj K v (x k)`.
  simp only [← toPlaces_apply]

/-- The local images of a submodule of finite index of `Ô^ι` are `⊤` at all but finitely many
places. -/
theorem finite_setOf_localSubmodule_ne_top
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0) :
    {v | M.localSubmodule v ≠ ⊤}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_forall_mem_comap_ofPlaces hM
  exact S.finite_toSet.subset fun v hv ↦ by_contra fun h ↦ hv (Submodule.component_eq_top _ hS h)

/-- **The index of a submodule of finite index of `Ô^ι` is the product of the local indices.** For
a submodule `M` of finite index of `Ô^ι` and a finite set `S` of places outside which the local
images `M_v` are `⊤`, `[Ô^ι : M] = ∏_{v ∈ S} [𝒪_v^ι : M_v]`. -/
theorem cardQuot_eq_prod_cardQuot_localSubmodule
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0)
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∉ S, M.localSubmodule v = ⊤) :
    M.cardQuot = ∏ v ∈ S, (M.localSubmodule v).cardQuot := by
  rw [← TauCeti.cardQuot_piRing _ hS, ← Submodule.cardQuot_comap_of_surjective toPlaces_surjective,
    comap_toPlaces_piRing_localSubmodule hM]

/-- The local images of a submodule of finite index of `Ô^ι` have finite index. -/
theorem cardQuot_localSubmodule_ne_zero
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K)} (hM : M.cardQuot ≠ 0)
    (v : HeightOneSpectrum R) : (M.localSubmodule v).cardQuot ≠ 0 := by
  classical
  have hS : ∀ w ∉ insert v (finite_setOf_localSubmodule_ne_top hM).toFinset,
      M.localSubmodule w = ⊤ := fun w hw ↦ by
    simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
      not_not] at hw
    exact hw.2
  rw [cardQuot_eq_prod_cardQuot_localSubmodule hM hS, Finset.prod_ne_zero_iff] at hM
  exact hM v (Finset.mem_insert_self _ _)

variable (K ι) in
/-- **Submodules of finite index of `Ô^ι`, place by place.** `M ↦ (M_v)_v` is a bijection from
the submodules of finite index of `Ô^ι` onto the families of submodules of finite index
`M_v ≤ 𝒪_v^ι`, one for each height one prime `v` of `R`, that are `⊤` at all but finitely many
places. Its inverse sends `(M_v)_v` to the vectors whose image at every place `v` lies in
`M_v`. -/
noncomputable def finiteIndexSubmoduleEquiv :
    {M : Submodule (integralAdeles R K) (ι → integralAdeles R K) // M.cardQuot ≠ 0} ≃
      {p : ∀ v : HeightOneSpectrum R,
          Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
        {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0} where
  toFun M := ⟨M.val.localSubmodule, finite_setOf_localSubmodule_ne_top M.property,
    cardQuot_localSubmodule_ne_zero M.property⟩
  invFun p := ⟨(TauCeti.piRing p.val).comap (toPlaces K ι), by
    classical
    rw [Submodule.cardQuot_comap_of_surjective toPlaces_surjective,
      TauCeti.cardQuot_piRing p.val (S := p.property.1.toFinset) fun v hv ↦ by simpa using hv,
      Finset.prod_ne_zero_iff]
    exact fun v _ ↦ p.property.2 v⟩
  left_inv M := Subtype.ext (comap_toPlaces_piRing_localSubmodule M.property)
  right_inv p := by
    refine Subtype.ext (funext fun v ↦ ?_)
    -- By definition, the local images are the components of the preimage under `ofPlaces`.
    exact (congrArg (Submodule.component · v)
      (Submodule.comap_comap_of_leftInverse toPlaces_ofPlaces _)).trans
      (TauCeti.component_piRing p.val v)

/-- The bijection `finiteIndexSubmoduleEquiv` sends `M` to its family of local images. -/
@[simp]
theorem coe_finiteIndexSubmoduleEquiv_apply
    (M : {M : Submodule (integralAdeles R K) (ι → integralAdeles R K) // M.cardQuot ≠ 0}) :
    (finiteIndexSubmoduleEquiv K ι M : ∀ v : HeightOneSpectrum R,
      Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K)) =
      M.val.localSubmodule :=
  (rfl)

/-- The inverse of `finiteIndexSubmoduleEquiv` sends `(M_v)_v` to the preimage of their product
under `toPlaces K ι`. -/
private theorem coe_finiteIndexSubmoduleEquiv_symm_apply
    (p : {p : ∀ v : HeightOneSpectrum R,
          Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
        {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0}) :
    ((finiteIndexSubmoduleEquiv K ι).symm p).val = (TauCeti.piRing p.val).comap (toPlaces K ι) :=
  (rfl)

/-- The submodule of `Ô^ι` with local images `(M_v)_v` consists of the vectors whose image at
every place `v` lies in `M_v`. -/
@[simp]
theorem mem_finiteIndexSubmoduleEquiv_symm_apply
    (p : {p : ∀ v : HeightOneSpectrum R,
          Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
        {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0})
    {x : ι → integralAdeles R K} :
    x ∈ ((finiteIndexSubmoduleEquiv K ι).symm p).val ↔
      ∀ v, (fun k ↦ integralProj K v (x k)) ∈ p.val v := by
  rw [coe_finiteIndexSubmoduleEquiv_symm_apply, Submodule.mem_comap, TauCeti.mem_piRing]
  -- The `v`-component of `toPlaces K ι x` is `fun k ↦ integralProj K v (x k)`.
  simp only [← toPlaces_apply]

/-- The index of the submodule of `Ô^ι` with local images `(M_v)_v` is `∏_{v ∈ S} [𝒪_v^ι : M_v]`,
for any finite set `S` of places outside which `M_v = ⊤`. -/
theorem cardQuot_finiteIndexSubmoduleEquiv_symm_apply
    (p : {p : ∀ v : HeightOneSpectrum R,
          Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
        {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0})
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∉ S, p.val v = ⊤) :
    ((finiteIndexSubmoduleEquiv K ι).symm p).val.cardQuot =
      ∏ v ∈ S, (p.val v).cardQuot := by
  rw [coe_finiteIndexSubmoduleEquiv_symm_apply,
    Submodule.cardQuot_comap_of_surjective toPlaces_surjective, TauCeti.cardQuot_piRing p.val hS]

end IsDedekindDomain.FiniteAdeleRing
