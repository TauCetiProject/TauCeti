/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Quotient.BoundedTorsion
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Exactness and kernel comparison for adic completion

Completion preserves injectivity and right exactness when a uniform shift bounds the induced
filtration on the first module by its adic filtration. In particular, this applies when the
first map is injective modulo every power of the defining ideal.

For a principal ideal `(r)`, bounded `r`-power torsion in the last term of a short exact
sequence supplies this shift. The modules need not be finite and the ring need not be
Noetherian. The torsion-free last-term criteria are the special case of shift zero.
Surjectivity on the right is already supplied by `AdicCompletion.map_surjective`.
In particular, completion commutes with kernels of maps whose target and cokernel
have bounded `r`-power torsion.

Over a principal ideal ring, an injective map whose range is saturated (`a • y` lies in the range
only if `y` does, for `a ≠ 0`) stays injective after completion at every ideal
(`AdicCompletion.map_injective_of_smul_mem_range`). For abelian groups this is the injectivity of
the completion of a subgroup with torsion-free quotient, such as the units of an integrally closed
domain inside the units of its fraction field.

These comparisons are used when completing complexes of sections: bounded torsion in the
next cohomology group controls the discrepancy between reduction of a kernel and the kernel
of reduction. This is the algebraic filtration step in the formal-section comparisons of
Stacks, Lemmas 52.3.2 (0BLD) and 52.12.7 (0EII); no sheaf-cohomology comparison is asserted here.

For an exact pair `(f, g)` extending to a complex `(g, h)`, bounds on `r`-power torsion in
`range g`, `range h`, and `ker h / range g` preserve middle exactness under `(r)`-adic
completion; an annihilating power for homology is a special case. This does not assert a
sheaf comparison or completeness of the section module.

Over a Noetherian ring, the Artin–Rees lemma supplies the uniform shift for every injective map into
a finite module (`AdicCompletion.exists_comap_pow_add_smul_top_le`), so the shift criteria recover
exactness of completion on finite modules without Mathlib's constraint that the modules lie in the
universe of the ring (`AdicCompletion.map_injective_of_injective`). In particular the completion of
the kernel of a map between finite modules is the kernel of the completed map
(`AdicCompletion.range_map_ker_subtype`, bundled as `AdicCompletion.kerEquiv`). With no
hypotheses, the completion of a map has the same image as the completion of the inclusion of its
image (`AdicCompletion.range_map_eq_range_map_subtype`). If `ψ : L → P` is a linear map
from a precomplete module to a separated one, and `ψ⁻¹(I ^ (n + k) P) ≤ I ^ n L` for a fixed `k`
and all `n`, then the cokernel of `ψ` is separated (`IsHausdorff.of_exact_of_surjective`).

`Function.Exact.linearEquivOfInjective` (import `TauCeti.LinearAlgebra.Exact` directly)
packages injectivity of the completed kernel inclusion
and middle exactness as the canonical kernel comparison over the completed ring: apply it to
the exact pair of completed maps and the injectivity of the completed inclusion.

An adically complete module is a quotient of a completed free module
(`AdicCompletion.exists_surjective_of_isAdicComplete`). For a principal ideal `(r)`,
`AdicCompletion.bijective_smul_quotient_range_of` gives a criterion for `r` to act bijectively on
the cokernel of the map from a module to its completion. These two results are adapted from
LogPrismatic (https://github.com/NicolasDiaz-WahlMath/LogPrismatic, Apache 2.0) by Nicolas Diaz-Wahl
and Claude.

The compatible-residue model of `AdicCompletion` and its residue evaluations are due to
Kenny Lau. Judith Ludwig and Christian Merten refactored the construction and supplied its
completed-ring module structure and functorial maps. The filtration-shift proofs adapt their
`AdicCompletion.map_injective` and `AdicCompletion.map_exact` in
`Mathlib.RingTheory.AdicCompletion.Exactness`, isolating the uniform shift from the Noetherian
Artin–Rees input. The finite-level exactness results are those of
`TauCeti.RingTheory.QuotSMulTop`; no new completion carrier is introduced.

## References

* [Stacks Project, Lemma 52.12.7](https://stacks.math.columbia.edu/tag/0EII),
  the bounded-torsion argument in formal-section comparison.
-/

public section

namespace Ideal

/-- Ideal-linear reduction is Mathlib's `reduceModIdeal`. -/
theorem mapQSMulTop_eq_reduceModIdeal {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (I : Ideal R) (f : M →ₗ[R] N) : I.mapQSMulTop f = f.reduceModIdeal I := by
  ext x
  induction x using Submodule.Quotient.induction_on with | H m =>
    simp only [mapQSMulTop_mk, LinearMap.reduceModIdeal_apply]

end Ideal

namespace LinearMap

/-- Injectivity modulo an ideal bounds the induced filtration by the ideal filtration. -/
theorem comap_smul_top_le_of_reduceModIdeal_injective {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I : Ideal R} {f : M →ₗ[R] N} (hf : Function.Injective (f.reduceModIdeal I)) :
    (I • (⊤ : Submodule R N)).comap f ≤ I • (⊤ : Submodule R M) := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply hf
  rw [reduceModIdeal_apply, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mp hx)

end LinearMap

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- Completion preserves injectivity whenever the induced filtration is bounded above by a
fixed shift of the adic filtration. The comparison itself also allows a noninjective `f`
whose kernel lies in every power of `I`. -/
theorem map_injective_of_comap_pow_smul_top_le {k : ℕ}
    (hbound : ∀ n, (I ^ (n + k) • (⊤ : Submodule R N)).comap f ≤ I ^ n • ⊤) :
    Function.Injective (map I f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply AdicCompletion.ext
  intro n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + k))
  have hfa : f a ∈ I ^ (n + k) • (⊤ : Submodule R N) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have hz := congrArg (fun z ↦ z.val (n + k)) hx
    simpa only [map_val_apply, ← ha, LinearMap.reduceModIdeal_apply, val_zero, Pi.zero_apply]
      using hz
  have ha' : a ∈ I ^ n • (⊤ : Submodule R M) := hbound n hfa
  rw [← x.property (Nat.le_add_right n k), ← ha]
  simpa using (Submodule.Quotient.mk_eq_zero _).mpr ha'

/-- Completion preserves a right exact sequence if the induced filtration on the first
module is bounded above by a fixed shift of its adic filtration. No finite-generation or
Noetherian assumption is needed. -/
theorem map_exact_of_comap_pow_smul_top_le {k : ℕ}
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hbound : ∀ n, (I ^ (n + k) • (⊤ : Submodule R N)).comap f ≤ I ^ n • ⊤) :
    Function.Exact (map I f) (map I g) := by
  classical
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range ?_ fun y hy ↦ ?_
  · rw [map_comp, hfg.linearMap_comp_eq_zero, map_zero]
  -- Lift the residue at level `n + k` to the first module; the shift makes these lifts Cauchy.
  have hpre (n : ℕ) : ∃ a : M,
      Submodule.Quotient.mk (p := I ^ (n + k) • (⊤ : Submodule R N)) (f a) =
        y.val (n + k) := by
    have hz : g.reduceModIdeal (I ^ (n + k)) (y.val (n + k)) = 0 := by
      simpa only [map_val_apply, val_zero, Pi.zero_apply]
        using congrArg (fun z ↦ z.val (n + k)) hy
    rw [← Ideal.mapQSMulTop_eq_reduceModIdeal] at hz
    obtain ⟨a, ha⟩ := (Ideal.mapQSMulTop_exact (I ^ (n + k)) hfg hg _).mp hz
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨a, by simpa only [Ideal.mapQSMulTop_mk] using ha⟩
  choose a ha using hpre
  have hres {m n : ℕ} (hmn : m ≤ n) :
      Submodule.Quotient.mk (p := I ^ (m + k) • (⊤ : Submodule R N)) (f (a n)) =
        y.val (m + k) := by
    have h := congrArg (transitionMap I N (Nat.add_le_add_right hmn k)) (ha n)
    simpa only [← Submodule.mkQ_apply, Submodule.factor_mk, y.property] using h
  have hsmall {m n : ℕ} (hmn : m ≤ n) :
      a n - a m ∈ I ^ m • (⊤ : Submodule R M) := by
    apply hbound m
    rw [Submodule.mem_comap]
    apply (Submodule.Quotient.mk_eq_zero _).mp
    simp only [map_sub, Submodule.Quotient.mk_sub, hres hmn, ha m, sub_self]
  let x := AdicCauchySequence.mk I M a fun n ↦ SModEq.symm (SModEq.sub_mem.mpr
    (hsmall (Nat.le_succ n)))
  refine ⟨mk I M x, AdicCompletion.ext fun n ↦ ?_⟩
  have h := congrArg (transitionMap I N (Nat.le_add_right n k)) (ha n)
  simp only [x, map_val_apply, mk_apply_coe, AdicCauchySequence.mk_coe,
    Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply]
  simpa only [← Submodule.mkQ_apply, Submodule.factor_mk, y.property] using h

/-- If a linear map is injective modulo every power of an ideal, its completion is injective. -/
theorem map_injective_of_reduceModIdeal_injective
    (hf : ∀ n : ℕ, Function.Injective (f.reduceModIdeal (I ^ n))) :
    Function.Injective (map I f) := by
  apply map_injective_of_comap_pow_smul_top_le (k := 0)
  simpa only [Nat.add_zero] using
    fun n ↦ LinearMap.comap_smul_top_le_of_reduceModIdeal_injective (hf n)

/-- Completion preserves a right exact sequence if its first map is injective modulo every
power of the defining ideal. No finiteness hypothesis is needed. -/
theorem map_exact_of_reduceModIdeal_injective
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hf : ∀ n : ℕ, Function.Injective (f.reduceModIdeal (I ^ n))) :
    Function.Exact (map I f) (map I g) := by
  apply map_exact_of_comap_pow_smul_top_le (k := 0) hfg hg
  simpa only [Nat.add_zero] using
    fun n ↦ LinearMap.comap_smul_top_le_of_reduceModIdeal_injective (hf n)

end AdicCompletion

/-- **Separatedness of a cokernel.** Let `ψ : L → P` and `φ : P → Q` form an exact sequence
`L → P → Q → 0`, with `L` precomplete and `P` separated for the `I`-adic topology. If the
filtration `ψ⁻¹(I ^ (n + k) P)` on `L` is bounded by `I ^ n L` for a fixed shift `k`, then the
image of `ψ` is closed, that is, `Q` is `I`-adically separated. -/
theorem IsHausdorff.of_exact_of_surjective {R : Type*} [CommRing R] {I : Ideal R}
    {L P Q : Type*} [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [IsPrecomplete I L] [IsHausdorff I P]
    {ψ : L →ₗ[R] P} {φ : P →ₗ[R] Q} (hexact : Function.Exact ψ φ)
    (hφ : Function.Surjective φ) {k : ℕ}
    (hk : ∀ n, (I ^ (n + k) • ⊤ : Submodule R P).comap ψ ≤ I ^ n • ⊤) :
    IsHausdorff I Q := by
  rw [← AdicCompletion.of_injective_iff, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := hφ x
  -- As `φ p` vanishes in the completion of `Q`, `p` is the image of an element of the completion
  -- of `L`, which comes from `L` by precompleteness.
  obtain ⟨y, hy⟩ := (AdicCompletion.map_exact_of_comap_pow_smul_top_le hexact hφ hk _).mp
    (by rw [AdicCompletion.map_of, hx])
  obtain ⟨l, rfl⟩ := AdicCompletion.of_surjective I L y
  rw [AdicCompletion.map_of] at hy
  rw [← AdicCompletion.of_injective I P hy, hexact.apply_apply_eq_zero]

namespace AdicCompletion

variable {R : Type*} [CommRing R]
variable {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P} {r : R} {k : ℕ}

/-- Principal-adic completion preserves injectivity on the left of an exact sequence when the
last term has bounded `r`-power torsion. Surjectivity of the second map is not required. -/
theorem map_span_singleton_injective_of_bounded_torsion
    {P : Type*} [AddCommMonoid P] [Module R P] {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (htors : ∀ (n : ℕ) (x : P), r ^ n • x = 0 → r ^ k • x = 0) :
    Function.Injective (map (Ideal.span {r}) f) :=
  map_injective_of_comap_pow_smul_top_le
    (LinearMap.comap_pow_smul_top_le_of_bounded_torsion hf hfg htors)

/-- Principal-adic completion preserves a right exact sequence whose last term has bounded
`r`-power torsion. Injectivity of the first map is not required. For a short exact sequence,
use `map_span_singleton_injective_of_bounded_torsion` for injectivity on the left and
`map_surjective` for surjectivity on the right. -/
theorem map_span_singleton_exact_of_bounded_torsion
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (htors : ∀ (n : ℕ) (x : P), r ^ n • x = 0 → r ^ k • x = 0) :
    Function.Exact (map (Ideal.span {r}) f) (map (Ideal.span {r}) g) := by
  have hfg' : Function.Exact f.range.subtype g := by
    apply f.surjective_rangeRestrict.comp_exact_iff_exact.mp
    rwa [f.subtype_comp_rangeRestrict]
  have he := map_exact_of_comap_pow_smul_top_le hfg' hg
    (LinearMap.comap_pow_smul_top_le_of_bounded_torsion f.range.injective_subtype hfg' htors)
  rw [← f.subtype_comp_rangeRestrict, ← map_comp]
  exact (map_surjective _ f.surjective_rangeRestrict).comp_exact_iff_exact.mpr he

/-- A short exact sequence whose last term is `r`-torsion-free remains injective on the left
after `(r)`-adic completion. The modules need not be finite. -/
theorem map_span_singleton_injective_of_isSMulRegular
    {P : Type*} [AddCommMonoid P] [Module R P] {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hr : IsSMulRegular P r) :
    Function.Injective (map (Ideal.span {r}) f) :=
  map_span_singleton_injective_of_bounded_torsion (k := 0) hf hfg
    fun n x h ↦ by simpa using (hr.pow n).right_eq_zero_of_smul h

/-- Principal-adic completion preserves a right exact sequence when the parameter acts
injectively on the last term, without any Noetherian or finite-generation assumption. Together
with `map_span_singleton_injective_of_isSMulRegular` and `map_surjective`, this also gives all
three parts of short exactness when the first map is injective. -/
theorem map_span_singleton_exact_of_isSMulRegular
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (hr : IsSMulRegular P r) :
    Function.Exact (map (Ideal.span {r}) f) (map (Ideal.span {r}) g) :=
  map_span_singleton_exact_of_bounded_torsion (k := 0) hfg hg
    fun n x h ↦ by simpa using (hr.pow n).right_eq_zero_of_smul h

/-- An inclusion in an exact pair remains injective after principal-adic completion when
parameter-power torsion in the last map's range is bounded. -/
theorem map_span_singleton_injective_of_bounded_torsion_range
    {P : Type*} [AddCommMonoid P] [Module R P] {g : N →ₗ[R] P} {l : ℕ}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hrange : ∀ (n : ℕ) (y : g.range), r ^ n • y = 0 → r ^ l • y = 0) :
    Function.Injective (map (Ideal.span {r}) f) :=
  map_span_singleton_injective_of_bounded_torsion hf hfg.rangeRestrict hrange

/-- Completion preserves middle exactness when parameter-power torsion is bounded in both
the last map's range and its cokernel. The last map need not be surjective. For the kernel
sequence, apply this to `g.exact_subtype_ker_map`. -/
theorem map_span_singleton_exact_of_bounded_torsion_range_of_bounded_torsion_coker {l : ℕ}
    (hfg : Function.Exact f g)
    (hrange : ∀ (n : ℕ) (y : g.range), r ^ n • y = 0 → r ^ l • y = 0)
    (hbound : ∀ (n : ℕ) (x : P ⧸ g.range), r ^ n • x = 0 → r ^ k • x = 0) :
    Function.Exact (map (Ideal.span {r}) f) (map (Ideal.span {r}) g) := by
  have hi := map_span_singleton_injective_of_bounded_torsion g.range.injective_subtype
    (LinearMap.exact_subtype_mkQ g.range) hbound
  have hc := map_span_singleton_exact_of_bounded_torsion hfg.rangeRestrict
    g.surjective_rangeRestrict hrange
  rw [← g.subtype_comp_rangeRestrict, ← map_comp]
  exact hi.comp_exact_iff_exact.mpr hc

variable {Q : Type*} [AddCommMonoid Q] [Module R Q] {h : P →ₗ[R] Q} {l m : ℕ}

/-- For an exact pair `(f, g)` extending to a complex `(g, h)`, bounds on `r`-power torsion
in `range g`, `range h`, and `ker h / range g` preserve middle exactness under `(r)`-adic
completion. -/
theorem map_span_singleton_exact_of_bounded_torsion_range_of_bounded_torsion_homology
    (hfg : Function.Exact f g) (hgh : h ∘ₗ g = 0)
    (hrange : ∀ (n : ℕ) (y : g.range), r ^ n • y = 0 → r ^ l • y = 0)
    (hrangeP : ∀ (n : ℕ) (z : h.range), r ^ n • z = 0 → r ^ m • z = 0)
    (hH : ∀ (n : ℕ) (y : P), y ∈ h.ker → r ^ n • y ∈ g.range → r ^ k • y ∈ g.range) :
    Function.Exact (map (Ideal.span {r}) f) (map (Ideal.span {r}) g) :=
  map_span_singleton_exact_of_bounded_torsion_range_of_bounded_torsion_coker hfg hrange
    (g.pow_smul_coker_eq_zero_of_bounded_torsion_of_pow_smul_eq_zero hgh hrangeP hH)

/-- For an exact pair `(f, g)` extending to a complex `(g, h)`, `(r)`-adic completion preserves
middle exactness if `r`-power torsion is bounded in `range g` and `range h` and a fixed power
of `r` kills `ker h / range g`. In a Čech complex the latter is the first-cohomology
obstruction. -/
theorem map_span_singleton_exact_of_bounded_torsion_range_of_pow_smul_mem_range
    (hfg : Function.Exact f g) (hgh : h ∘ₗ g = 0)
    (hrange : ∀ (n : ℕ) (y : g.range), r ^ n • y = 0 → r ^ l • y = 0)
    (hrangeP : ∀ (n : ℕ) (z : h.range), r ^ n • z = 0 → r ^ m • z = 0)
    (hkill : ∀ y ∈ h.ker, r ^ k • y ∈ g.range) :
    Function.Exact (map (Ideal.span {r}) f) (map (Ideal.span {r}) g) :=
  map_span_singleton_exact_of_bounded_torsion_range_of_bounded_torsion_homology
    hfg hgh hrange hrangeP
    (fun _ y hy _ ↦ hkill y hy)

end AdicCompletion

namespace AdicCompletion

variable {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a principal ideal ring, completion at every ideal preserves injectivity of a map with
saturated range: one such that `a • y` lies in the range only if `y` does, for every `a ≠ 0`.
For abelian groups this applies to a subgroup `H ≤ G` with torsion-free quotient `G ⧸ H`,
completed at any ideal of `ℤ`. Neither module need be finitely generated. For a single principal
ideal `(r)` with `r ≠ 0`, only saturation under `r` is needed; that is the cokernel form
`map_span_singleton_injective_of_isSMulRegular`. -/
theorem map_injective_of_smul_mem_range (I : Ideal R) {f : M →ₗ[R] N}
    (hf : Function.Injective f)
    (hsat : ∀ a : R, a ≠ 0 → ∀ y : N, a • y ∈ LinearMap.range f → y ∈ LinearMap.range f) :
    Function.Injective (map I f) := by
  refine map_injective_of_comap_pow_smul_top_le (k := 0) fun n x hx ↦ ?_
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (I ^ n)
  rw [Nat.add_zero, ha, Submodule.ideal_span_singleton_smul, Submodule.mem_comap,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  rw [ha, Submodule.ideal_span_singleton_smul]
  obtain ⟨y, -, hy⟩ := hx
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_smul, eq_comm, map_eq_zero_iff f hf] at hy
    simp [hy]
  · obtain ⟨z, rfl⟩ := hsat a ha0 y ⟨x, hy.symm⟩
    exact (Submodule.mem_smul_pointwise_iff_exists ..).mpr
      ⟨z, trivial, hf (by rw [map_smul, hy])⟩

end AdicCompletion

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R)
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The Artin–Rees bound for an injective map.** Over a Noetherian ring, an injective linear map
`f` into a finite module bounds the filtration induced on its source by a fixed shift of the adic
filtration, which is the hypothesis of `AdicCompletion.map_injective_of_comap_pow_smul_top_le` and
`AdicCompletion.map_exact_of_comap_pow_smul_top_le`. -/
theorem exists_comap_pow_add_smul_top_le [IsNoetherianRing R] [Module.Finite R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    ∃ k, ∀ n, (I ^ (n + k) • (⊤ : Submodule R N)).comap f ≤ I ^ n • ⊤ := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f)
  refine ⟨k, fun n x hx ↦ ?_⟩
  have hmem : f x ∈ I ^ (n + k) • ⊤ ⊓ LinearMap.range f := ⟨hx, x, rfl⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel] at hmem
  obtain ⟨y, hy, hxy⟩ : f x ∈ (I ^ n • ⊤ : Submodule R M).map f := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (smul_mono_right _ inf_le_right : I ^ n • (I ^ k • ⊤ ⊓ LinearMap.range f) ≤ _) hmem
  exact hf hxy ▸ hy

/-- **Completion preserves injective maps into finite modules.** Over a Noetherian ring, the
completion of an injective linear map into a finite module is injective. Unlike Mathlib's
`AdicCompletion.map_injective`, the modules need not lie in the universe of the ring. -/
theorem map_injective_of_injective [IsNoetherianRing R] [Module.Finite R N] {f : M →ₗ[R] N}
    (hf : Function.Injective f) : Function.Injective (map I f) :=
  have ⟨_, hk⟩ := exists_comap_pow_add_smul_top_le I hf
  map_injective_of_comap_pow_smul_top_le hk

/-- **The image of a completed map.** The completion of `f` has the same image as the completion of
the inclusion of the image of `f`, because the completion of the corestriction of `f` to its image
is surjective. No finiteness assumption is needed. -/
theorem range_map_eq_range_map_subtype (f : M →ₗ[R] N) :
    LinearMap.range (map I f) = LinearMap.range (map I (LinearMap.range f).subtype) := by
  conv_lhs => rw [← f.subtype_comp_rangeRestrict]
  rw [← map_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (map_surjective I f.surjective_rangeRestrict))]

/-- **The kernel of a completed map.** Over a Noetherian ring, for a linear map `f` between finite
modules, the completion of the inclusion of the kernel of `f` has image the kernel of the
completion of `f`. -/
theorem range_map_ker_subtype [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]
    (f : M →ₗ[R] N) :
    LinearMap.range (map I (LinearMap.ker f).subtype) = LinearMap.ker (map I f) := by
  have hexact := (LinearMap.exact_subtype_ker_map f).rangeRestrict
  obtain ⟨k, hk⟩ := exists_comap_pow_add_smul_top_le I (LinearMap.ker f).injective_subtype
  have hinj := map_injective_of_injective I (LinearMap.range f).injective_subtype
  conv_rhs => rw [← f.subtype_comp_rangeRestrict]
  ext x
  rw [← map_comp, LinearMap.mem_ker, LinearMap.comp_apply]
  refine ((map_exact_of_comap_pow_smul_top_le hexact f.surjective_rangeRestrict hk)
    x).symm.trans ⟨fun h ↦ by rw [h, _root_.map_zero], fun h ↦ hinj ?_⟩
  rw [h, _root_.map_zero]

/-- **The completed kernel.** Over a Noetherian ring, for a linear map `f` between finite modules,
the completion of the kernel of `f` is the kernel of the completion of `f`, through the completion
of the inclusion of the kernel. -/
noncomputable def kerEquiv [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]
    (f : M →ₗ[R] N) :
    AdicCompletion I (LinearMap.ker f) ≃ₗ[AdicCompletion I R] LinearMap.ker (map I f) :=
  (LinearEquiv.ofInjective _
    (map_injective_of_injective I (LinearMap.ker f).injective_subtype)).trans
    (LinearEquiv.ofEq _ _ (range_map_ker_subtype I f))

/-- `AdicCompletion.kerEquiv` sends a completed element of the kernel to its image under the
completion of the inclusion of the kernel. -/
@[simp]
theorem coe_kerEquiv_apply [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]
    (f : M →ₗ[R] N) (k : AdicCompletion I (LinearMap.ker f)) :
    (kerEquiv I f k : AdicCompletion I M) = map I (LinearMap.ker f).subtype k := by
  simp [kerEquiv]

/-- **Completed free presentations.** An `I`-adically complete module is a quotient of the
completion of a free module. -/
theorem exists_surjective_of_isAdicComplete (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [IsAdicComplete I M] :
    ∃ π : AdicCompletion I (M →₀ R) →ₗ[R] M, Function.Surjective π :=
  ⟨(ofLinearEquiv I M).symm ∘ₗ (map I (Finsupp.linearCombination R id)).restrictScalars R,
    (ofLinearEquiv I M).symm.surjective.comp
      (map_surjective I (Finsupp.linearCombination_id_surjective R M))⟩

/-- Let `H` be the `(r)`-adic completion of a module `M`. If every element of `H` killed by `r` is a
combination of multiples `a • z` with `a r = 0`, then `r` acts bijectively on the quotient of `H` by
the image of `M`. -/
theorem bijective_smul_quotient_range_of {r : R}
    (h : Submodule.torsionBy R (AdicCompletion (Ideal.span {r}) M) r ≤
      (Ideal.span {r}).annihilator • ⊤) :
    Function.Bijective fun c : AdicCompletion (Ideal.span {r}) M ⧸
      LinearMap.range (of (Ideal.span {r}) M) ↦ r • c := by
  have hr : (Ideal.span {r}).FG := Submodule.fg_span_singleton r
  refine ⟨(isSMulRegular_quotient_iff_mem_of_smul_mem _ r).mpr ?_,
    Submodule.surjective_smul_quotient_iff_sup_smul_top_eq_top.mpr <| by
      rw [← Submodule.ideal_span_singleton_smul]
      exact range_of_sup_smul_top_eq_top hr M⟩
  rintro x ⟨m, hm⟩
  -- `r x = of m` forces `m = r m'`, so `x - of m'` is killed by `r`.
  have hm' : m ∈ Ideal.span {r} • (⊤ : Submodule R M) := comap_of_smul_top_le hr M <| by
    rw [Submodule.mem_comap, Submodule.ideal_span_singleton_smul, hm]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  rw [Submodule.ideal_span_singleton_smul] at hm'
  obtain ⟨m', -, rfl⟩ := hm'
  have hx : x - of _ M m' ∈ Submodule.torsionBy R _ r := by
    rw [Submodule.mem_torsionBy_iff, smul_sub, ← map_smul]
    exact sub_eq_zero.mpr hm.symm
  -- If `a r = 0`, then `a H = a M`, since `H = M + r H`.
  have hle : (Ideal.span {r}).annihilator • ⊤ ≤ LinearMap.range (of (Ideal.span {r}) M) := by
    refine Submodule.smul_le.mpr fun a ha z _ ↦ ?_
    obtain ⟨m₁, w, rfl⟩ := exists_eq_of_add_smul z
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at ha
    exact ⟨a • m₁, by rw [smul_add, smul_smul, ha, zero_smul, add_zero, map_smul]⟩
  simpa using add_mem (hle (h hx)) (LinearMap.mem_range_self _ m')

end AdicCompletion
