/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# The powers of the extended ideal in the adic completion of a ring

Let `I` be a finitely generated ideal of a commutative ring `R` and `R̂ = AdicCompletion I R`.
The kernel of the projection `R̂ → R ⧸ I ^ n` is the extension `I ^ n R̂` of `I ^ n`. Mathlib
records the case `n = 1` (`AdicCompletion.ker_evalOneₐ_eq_map`); the general case identifies
the `I R̂`-adic filtration of `R̂` with the kernels of the projections, so that
`R̂ ⧸ I ^ n R̂ ≃ R ⧸ I ^ n`. Consequently the canonical map `R → R̂` identifies `I ^ n` with the
preimage of `I ^ n R̂`, and every element of `R̂` is congruent modulo `I ^ n R̂` to the image of an
element of `R`, so the image of `R` is dense in `R̂` for the `I R̂`-adic topology. An algebra
homomorphism `f : S →ₐ[R] S'` with `I ≤ I'.comap f` induces a map of completions
`AdicCompletion I S → AdicCompletion I' S'`, continuous for the adic topologies of the extended
ideals `I · AdicCompletion I S` and `I' · AdicCompletion I' S'`.

If `R` is Hausdorff for the `I`-adic topology, then `R → R̂` is injective, so `R̂` has the
exponential characteristic of `R`.

## Main results

* `AdicCompletion.ker_evalₐ_eq_map_pow`: the kernel of `R̂ → R ⧸ I ^ n` is `I ^ n R̂`.
* `AdicCompletion.ker_toQuotient`: the kernel of `toQuotient` for any ideal containing a
  power of the finitely generated completion ideal.
* `AdicCompletion.quotientMapPowAlgEquiv`: the isomorphism of `R`-algebras
  `R̂ ⧸ I ^ n R̂ ≃ R ⧸ I ^ n`.
* `AdicCompletion.algebraMap_mem_map_pow_iff`: the image of `x ∈ R` lies in `I ^ n R̂` if and
  only if `x ∈ I ^ n`.
* `AdicCompletion.exists_sub_algebraMap_mem_map_pow`: every element of `R̂` is congruent
  modulo `I ^ n R̂` to the image of an element of `R`.
* `AdicCompletion.of_smul`: the canonical map `N → N̂` from an `R̂`-module to its `I`-adic
  completion is `R̂`-linear.
* `AdicCompletion.ringHom_ext`: two ring homomorphisms out of `R̂` into a ring that is Hausdorff
  for an ideal `J`, which carry `I R̂` into `J` and agree on the image of `R`, are equal.
* `AdicCompletion.quotientMap_algebraMap_bijective`: the map `R ⧸ I ^ n → R̂ ⧸ (I R̂) ^ n` induced
  by `R → R̂` is bijective; `AdicCompletion.quotientMap_algebraMap_bijective_one` is the case
  `n = 1`.
* `AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le`: more generally, the map
  `R ⧸ K → R̂ ⧸ K R̂` is bijective for every ideal `K` containing a power of `I`.
* `AdicCompletion.denseRange_algebraMap`: the image of `R` is dense in `R̂` for the `I R̂`-adic
  topology.
* `AdicCompletion.continuous_mapₐ`: for an algebra homomorphism `f : S →ₐ[R] S'` with
  `I ≤ I'.comap f`, the induced map of completions is continuous for the adic topologies of the
  extended ideals `I · AdicCompletion I S` and `I' · AdicCompletion I' S'`.
* `AdicCompletion.expChar`: the `I`-adic completion of an `I`-adically Hausdorff ring has the
  exponential characteristic of the ring.
* `AdicCompletion.isLocalHom_algebraMap_of_le_jacobson`: the canonical map `R → R̂` is a local
  homomorphism whenever `I ≤ Ring.jacobson R`.
* `AdicCompletion.algebraMap_surjective_iff`, `AdicCompletion.algebraMap_surjective`: the
  canonical map `R → R̂` is surjective if and only if `R` is `I`-adically precomplete.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §7.2.
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- For a finitely generated ideal `I`, the kernel of the projection of the adic completion
onto `R ⧸ I ^ n` is the extension of `I ^ n` to the completion. -/
theorem ker_evalₐ_eq_map_pow (fg : I.FG) (n : ℕ) :
    RingHom.ker (evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n) =
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (eval I R n).ker
  · have eq : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
    rw [RingHom.mem_ker, RingHom.coe_coe, ← factor_eval_eq_evalₐ I x eq.le, LinearMap.mem_ker]
    -- The factor map is the quotient equivalence from which `evalₐ` is built.
    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← pow_smul_top_eq_ker_eval fg, Ideal.smul_top_eq_map]

/-- For finitely generated `I` and any ideal `K` containing a power of `I`, the kernel of
the projection `AdicCompletion I R →+* R ⧸ K` is the extension of `K` to the completion. -/
theorem ker_toQuotient (I : Ideal R) {K : Ideal R} (hK : ∃ n : ℕ, I ^ n ≤ K) (hfg : I.FG) :
    RingHom.ker (toQuotient I hK) = K.map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨n, hn⟩ := hK
  have hcomp : (evalₐ I n).toRingHom.comp (algebraMap R (AdicCompletion I R)) =
      Ideal.Quotient.mk (I ^ n) :=
    RingHom.ext (evalₐ_of I n)
  have hker : RingHom.ker (evalₐ I n).toRingHom =
      (I ^ n).map (algebraMap R (AdicCompletion I R)) :=
    ker_evalₐ_eq_map_pow hfg n
  have hpullback : (K.map (Ideal.Quotient.mk (I ^ n))).comap (evalₐ I n).toRingHom =
      K.map (algebraMap R (AdicCompletion I R)) := by
    rw [← hcomp, ← Ideal.map_map,
      Ideal.comap_map_of_surjective' (evalₐ I n).toRingHom (surjective_evalₐ I n), hker]
    exact sup_eq_left.mpr (Ideal.map_mono hn)
  simpa only [toQuotient_eq I _ hn, ← RingHom.comap_ker, Ideal.Quotient.factor_ker] using hpullback

/-- For a finitely generated ideal `I`, the adic completion modulo the extension of `I ^ n` is
`R ⧸ I ^ n`: the isomorphism is induced by the projection `R̂ → R ⧸ I ^ n`. -/
noncomputable def quotientMapPowAlgEquiv (fg : I.FG) (n : ℕ) :
    (AdicCompletion I R ⧸ (I ^ n).map (algebraMap R (AdicCompletion I R))) ≃ₐ[R] R ⧸ I ^ n :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalₐ_eq_map_pow fg n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalₐ I n))

/-- The isomorphism `R̂ ⧸ I ^ n R̂ ≃ R ⧸ I ^ n` sends the class of `x` to its projection. -/
@[simp]
theorem quotientMapPowAlgEquiv_mk (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    quotientMapPowAlgEquiv fg n (Ideal.Quotient.mk _ x) = evalₐ I n x := by
  simp [quotientMapPowAlgEquiv]

/-- An element of `R` maps into the extension of `I ^ n` to the adic completion if and only if it
lies in `I ^ n`. -/
@[simp]
theorem algebraMap_mem_map_pow_iff (n : ℕ) {x : R} :
    algebraMap R (AdicCompletion I R) x ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) ↔
      x ∈ I ^ n := by
  refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
  have hker : (I ^ n).map (algebraMap R (AdicCompletion I R)) ≤
      RingHom.ker (evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    simp [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem, hy]
  simpa [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem] using hker h

/-- Every projection of an element of an extended ideal has a representative in the
original ideal. No finite generation of the completion ideal is needed. -/
theorem exists_mem_mk_eq_evalₐ {K : Ideal R} {x : AdicCompletion I R}
    (hx : x ∈ K.map (algebraMap R (AdicCompletion I R))) (e : ℕ) :
    ∃ a ∈ K, Ideal.Quotient.mk (I ^ e) a = evalₐ I e x := by
  apply (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (I ^ e))
    Ideal.Quotient.mk_surjective).mp
  have h := Ideal.mem_map_of_mem (evalₐ I e : AdicCompletion I R →+* R ⧸ I ^ e) hx
  have heq : (evalₐ I e : AdicCompletion I R →+* R ⧸ I ^ e).comp
      (algebraMap R (AdicCompletion I R)) =
      Ideal.Quotient.mk (I ^ e) := by
    ext a
    simp [Ideal.Quotient.algebraMap_eq]
  simpa only [Ideal.map_map, heq, AlgHom.coe_toRingHom] using h

/-- For a finitely generated ideal `I`, every element of the adic completion is congruent modulo
the extension of `I ^ n` to the image of an element of `R`. -/
theorem exists_sub_algebraMap_mem_map_pow (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    ∃ y : R, x - algebraMap R (AdicCompletion I R) y ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  refine ⟨y, ?_⟩
  rw [← ker_evalₐ_eq_map_pow fg, RingHom.mem_ker, RingHom.coe_coe, map_sub, ← hy]
  exact sub_eq_zero.mpr (evalₐ_of I n y).symm

/-- For a finitely generated ideal `I` and a module `N` over the completion `R̂` (with compatible
`R`-module structure), the canonical map `N → N̂` into the `I`-adic completion of `N` is
`R̂`-linear, and not only `R`-linear. -/
theorem of_smul (fg : I.FG) {N : Type*} [AddCommGroup N] [Module (AdicCompletion I R) N]
    [Module R N] [IsScalarTower R (AdicCompletion I R) N] (x : AdicCompletion I R) (m : N) :
    of I N (x • m) = x • of I N m := by
  ext n
  -- `x` is the image of some `y ∈ R` up to an element `d` of `I ^ n R̂`
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow fg n x
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)),
      x = d + algebraMap R _ y := ⟨_, hy, (sub_add_cancel _ _).symm⟩
  -- so `d • m` vanishes in `N ⧸ I ^ n N`, and `d` acts by zero on the `n`-th level of `N̂`
  have hm : d • m ∈ (I ^ n • ⊤ : Submodule R N) := by
    have h : d • m ∈ ((I ^ n).map (algebraMap R (AdicCompletion I R)) • ⊤ :
        Submodule (AdicCompletion I R) N) := Submodule.smul_mem_smul hd Submodule.mem_top
    rwa [← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top] at h
  have hx : evalₐ I n d = 0 := RingHom.mem_ker.mp ((ker_evalₐ_eq_map_pow fg n).ge hd)
  simpa [add_smul, smul_eval, hx, (Submodule.Quotient.mk_eq_zero _).mpr hm] using
    val_smul_eq_evalₐ_smul I n d (Submodule.Quotient.mk m)

/-- For a finitely generated ideal `I`, if two ring homomorphisms `R̂ → T` into a ring that is
Hausdorff for an ideal `J` both carry `I R̂` into `J` and their multiples by `c : T` agree on the
image of `R`, then `c * g x = c * h x` for every `x : R̂`. -/
theorem mul_eq_of_comp_mul_eq {T : Type*} [CommRing T] {J : Ideal T} [IsHausdorff J T]
    (fg : I.FG) {g h : AdicCompletion I R →+* T}
    (hg : I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap g)
    (hh : I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap h)
    (c : T)
    (H : ∀ y : R, c * g (algebraMap R (AdicCompletion I R) y) =
      c * h (algebraMap R (AdicCompletion I R) y))
    (x : AdicCompletion I R) : c * g x = c * h x := by
  refine congrFun (IsHausdorff.funext' (f := fun z ↦ c * g z) (g := fun z ↦ c * h z) J
    fun n z ↦ ?_) x
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow fg n z
  rw [Ideal.map_pow] at hy
  have hdiff : c * g z - c * h z =
      c * (g (z - algebraMap R _ y) - h (z - algebraMap R _ y)) := by
    rw [map_sub, map_sub, mul_sub, mul_sub, mul_sub, H y, sub_sub_sub_cancel_right]
  rw [Ideal.Quotient.eq, hdiff]
  exact Ideal.mul_mem_left _ c <|
    sub_mem (Ideal.map_mem_pow_of_le_comap g hg hy) (Ideal.map_mem_pow_of_le_comap h hh hy)

/-- **Ring homomorphisms out of the adic completion are determined on `R`.** For a finitely
generated ideal `I`, two ring homomorphisms `R̂ → T` into a ring that is Hausdorff for an ideal `J`,
which both carry `I R̂` into `J` and agree on the image of `R`, are equal. -/
theorem ringHom_ext {T : Type*} [CommRing T] {J : Ideal T} [IsHausdorff J T] (fg : I.FG)
    {g h : AdicCompletion I R →+* T}
    (hg : I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap g)
    (hh : I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap h)
    (H : g.comp (algebraMap R (AdicCompletion I R)) = h.comp (algebraMap R (AdicCompletion I R))) :
    g = h :=
  RingHom.ext fun x ↦ by
    simpa only [one_mul] using mul_eq_of_comp_mul_eq fg hg hh 1
      (fun y ↦ by simpa only [one_mul, RingHom.comp_apply] using RingHom.congr_fun H y) x

/-- Any ring homomorphism `φ : R →+* T` into a `J`-adically complete ring `T` with `I.map φ ≤ J`
extends to a ring homomorphism `AdicCompletion I R →+* T`. -/
noncomputable def liftOfComplete {T : Type*} [CommRing T] {J : Ideal T} [IsAdicComplete J T]
    (φ : R →+* T) (hφ : I.map φ ≤ J) : AdicCompletion I R →+* T := by
  letI : Algebra ℤ R := Ring.toIntAlgebra _
  letI : Algebra ℤ T := Ring.toIntAlgebra _
  exact (ofAlgEquiv J).symm.toAlgHom.toRingHom.comp
    (mapₐ φ.toIntAlgHom (Ideal.map_le_iff_le_comap.mp hφ)).toRingHom

/-- `liftOfComplete` extends `φ` along `AdicCompletion.of I R`. -/
@[simp]
theorem liftOfComplete_of {T : Type*} [CommRing T] {J : Ideal T} [IsAdicComplete J T]
    (φ : R →+* T) (hφ : I.map φ ≤ J) (r : R) :
    liftOfComplete φ hφ (of I R r) = φ r := by
  let : Algebra ℤ R := Ring.toIntAlgebra _
  let : Algebra ℤ T := Ring.toIntAlgebra _
  simp only [liftOfComplete, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom]
  rw [mapₐ_of, ofAlgEquiv_symm_of, RingHom.toIntAlgHom_apply]

/-- `liftOfComplete` extends `φ` along `algebraMap R (AdicCompletion I R)`. -/
@[simp]
theorem liftOfComplete_algebraMap {T : Type*} [CommRing T] {J : Ideal T} [IsAdicComplete J T]
    (φ : R →+* T) (hφ : I.map φ ≤ J) (r : R) :
    liftOfComplete φ hφ (algebraMap R (AdicCompletion I R) r) = φ r :=
  liftOfComplete_of φ hφ r

/-- `liftOfComplete` maps the extended ideal `I R̂` into `J`. -/
theorem map_le_comap_liftOfComplete {T : Type*} [CommRing T] {J : Ideal T} [IsAdicComplete J T]
    (φ : R →+* T) (hφ : I.map φ ≤ J) :
    I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap (liftOfComplete φ hφ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  simp only [Ideal.mem_comap, liftOfComplete_algebraMap]
  exact hφ (Ideal.mem_map_of_mem φ hr)

/-- Uniqueness of `liftOfComplete`: for finitely generated `I`, any ring homomorphism
`g : AdicCompletion I R →+* T` carrying `I R̂` into `J` and extending `φ` equals
`liftOfComplete φ hφ`. -/
theorem liftOfComplete_unique {T : Type*} [CommRing T] {J : Ideal T} [IsAdicComplete J T]
    (fg : I.FG) (φ : R →+* T) (hφ : I.map φ ≤ J) {g : AdicCompletion I R →+* T}
    (hg : I.map (algebraMap R (AdicCompletion I R)) ≤ J.comap g)
    (hcomp : g.comp (algebraMap R (AdicCompletion I R)) = φ) :
    g = liftOfComplete φ hφ :=
  ringHom_ext fg hg (map_le_comap_liftOfComplete φ hφ) (by
    ext r
    simp [← hcomp])

/-- For a finitely generated ideal `I`, the map `R ⧸ I ^ n → R̂ ⧸ (I R̂) ^ n` induced by the
canonical map `R → R̂` is bijective: `R` and its `I`-adic completion have the same reductions. -/
theorem quotientMap_algebraMap_bijective (fg : I.FG) (n : ℕ)
    {H : I ^ n ≤ ((I.map (algebraMap R (AdicCompletion I R))) ^ n).comap
      (algebraMap R (AdicCompletion I R))} :
    Function.Bijective (Ideal.quotientMap _ (algebraMap R (AdicCompletion I R)) H) := by
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rwa [Ideal.mem_comap, ← Ideal.map_pow, algebraMap_mem_map_pow_iff] at hx
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow fg n x
    rw [Ideal.map_pow] at hy
    exact ⟨Ideal.Quotient.mk _ y, (Ideal.Quotient.eq.mpr hy).symm⟩

/-- For a finitely generated ideal `I` and an ideal `K` containing a power of `I`, the map
`R ⧸ K → R̂ ⧸ K R̂` induced by the canonical map `R → R̂` is bijective: both are the quotient of
`R ⧸ I ^ n` by the image of `K`. -/
theorem quotientMap_algebraMap_bijective_of_pow_le (fg : I.FG) {K : Ideal R} {n : ℕ}
    (hK : I ^ n ≤ K) :
    Function.Bijective (Ideal.quotientMap (K.map (algebraMap R (AdicCompletion I R)))
      (algebraMap R (AdicCompletion I R)) Ideal.le_comap_map) := by
  -- the extension of `K` is the kernel of the projection `R̂ → R ⧸ K`
  have hker := ker_toQuotient I ⟨n, hK⟩ fg
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rwa [Ideal.mem_comap, ← hker, RingHom.mem_ker, algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, toQuotient_of, Ideal.Quotient.eq_zero_iff_mem] at hx
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (toQuotient I ⟨n, hK⟩ x)
    refine ⟨Ideal.Quotient.mk K r, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← hker, RingHom.mem_ker, map_sub,
      algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, toQuotient_of, hr, sub_self]

/-- For a finitely generated ideal `I`, the map `R ⧸ I → R̂ ⧸ I R̂` induced by the canonical map
`R → R̂` is bijective: the case `n = 1` of `AdicCompletion.quotientMap_algebraMap_bijective`. -/
theorem quotientMap_algebraMap_bijective_one (fg : I.FG) :
    Function.Bijective (Ideal.quotientMap (I.map (algebraMap R (AdicCompletion I R)))
      (algebraMap R (AdicCompletion I R)) Ideal.le_comap_map) := by
  -- `quotientMap_algebraMap_bijective` is stated for the powers `I ^ n`; here `n = 1`.
  convert quotientMap_algebraMap_bijective fg 1
    (H := by simpa only [pow_one] using Ideal.le_comap_map) using 3 <;> rw [pow_one]

open Topology in
/-- For a finitely generated ideal `I`, the image of `R` is dense in the adic completion for the
adic topology of the extension of `I`. -/
theorem denseRange_algebraMap [TopologicalSpace (AdicCompletion I R)] (fg : I.FG)
    (hI : IsAdic (I.map (algebraMap R (AdicCompletion I R)))) :
    DenseRange (algebraMap R (AdicCompletion I R)) := by
  refine fun x ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  obtain ⟨n, -, hn⟩ := (hI.hasBasis_nhds x).mem_iff.mp hU
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow fg n x
  rw [Ideal.map_pow] at hy
  refine ⟨_, hn ⟨_, neg_mem hy, ?_⟩, y, rfl⟩
  simp only [neg_sub, add_sub_cancel]

/-- The map of completions induced by an algebra homomorphism `f` with `I ≤ f⁻¹ I'` is continuous
for the adic topologies of the extended ideals, as it carries the extended ideal of `I` into that
of `I'`. -/
theorem continuous_mapₐ {S S' : Type*} [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
    {I : Ideal S} {I' : Ideal S'} (f : S →ₐ[R] S') (hf : I ≤ I'.comap f) :
    @Continuous _ _ (I.map (algebraMap S (AdicCompletion I S))).adicTopology
      (I'.map (algebraMap S' (AdicCompletion I' S'))).adicTopology (mapₐ f hf) := by
  let _ := (I.map (algebraMap S (AdicCompletion I S))).adicTopology
  let _ := (I'.map (algebraMap S' (AdicCompletion I' S'))).adicTopology
  refine (IsAdic.continuous_iff_exists_pos_pow_map_le (f := (mapₐ f hf : AdicCompletion I S →+*
    AdicCompletion I' S')) rfl rfl).2 ⟨1, one_pos, ?_⟩
  rw [pow_one, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro x hx
  simpa [algebraMap_apply] using
    Ideal.mem_map_of_mem (algebraMap S' (AdicCompletion I' S')) (Ideal.mem_comap.1 (hf hx))

/-- The completion of an `I`-adically Hausdorff ring has the exponential characteristic of the
ring, since the ring embeds into it. -/
instance expChar [IsHausdorff I R] (p : ℕ) [ExpChar R p] :
    ExpChar (AdicCompletion I R) p :=
  expChar_of_injective_algebraMap (of_injective I R) p

/-- If `I ≤ Ring.jacobson R`, then the canonical map `R →+* AdicCompletion I R` is a local
homomorphism. -/
theorem isLocalHom_algebraMap_of_le_jacobson (hI : I ≤ Ring.jacobson R) :
    IsLocalHom (algebraMap R (AdicCompletion I R)) := by
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson hI
  refine ⟨fun x hx ↦ isUnit_of_map_unit (Ideal.Quotient.mk I) x ?_⟩
  rw [← evalOneₐ_comp_algebraMap_eq_mk]
  exact hx.map (evalOneₐ I).toRingHom

/-- The canonical ring homomorphism `algebraMap R (AdicCompletion I R)` is surjective if and only
if `R` is `I`-adically precomplete. -/
theorem algebraMap_surjective_iff (I : Ideal R) :
    Function.Surjective (algebraMap R (AdicCompletion I R)) ↔ IsPrecomplete I R := by
  simpa only [Function.Surjective, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    using of_surjective_iff (I := I) (M := R)

/-- For an `I`-adically precomplete commutative ring `R`, the canonical ring homomorphism
`algebraMap R (AdicCompletion I R)` is surjective. -/
theorem algebraMap_surjective (I : Ideal R) [IsPrecomplete I R] :
    Function.Surjective (algebraMap R (AdicCompletion I R)) :=
  (algebraMap_surjective_iff I).mpr ‹_›

end AdicCompletion
