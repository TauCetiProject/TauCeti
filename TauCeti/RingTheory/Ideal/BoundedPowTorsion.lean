/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Ideal.ArtinRees

import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Bounded power torsion and the Artin–Rees property under a bounded isogeny

An element `f` of a commutative ring `R` has *bounded power torsion*
(`TauCeti.HasBoundedPowTorsion f`) if for every finitely generated `R`-module `N` a single power
of `f` kills the whole `f`-power torsion of `N`: there is `c` such that `f ^ k • y = 0` for some
`k` forces `f ^ c • y = 0`.

This property implies the Artin–Rees property of the principal ideal `(f)`
(`TauCeti.HasBoundedPowTorsion.isArtinRees`): if `f ^ (n + e) • y` lies in a submodule `M` and
`f ^ e` kills the `f`-power torsion of `N ⧸ M`, then already `f ^ e • y ∈ M`, so
`f ^ (n + e) • y ∈ f ^ n • M`. Bounded power torsion is visibly insensitive to bounded
`f`-torsion, whereas it is not known here whether the Artin–Rees property is, so it moves
along an injective ring map `R → S` whose cokernel is killed by a power of `f`. If
`algebraMap R S` is injective and a fixed power `f ^ c` carries `S` into the image of `R`, then
`f` has bounded power torsion on `R` if and only if its image does on `S`
(`TauCeti.hasBoundedPowTorsion_algebraMap_iff`). In one direction the
`S`-span of finitely many generators is, up to `f ^ c`, their `R`-span; in the other, the kernel
of `N → S ⊗[R] N` is killed by `f ^ c` (`TauCeti.pow_smul_eq_zero_of_one_tmul_eq_zero`), because
an `R`-linear map `S → R` lifting `s ↦ f ^ c • s`
(`TauCeti.exists_linearMap_algebraMap_apply_eq_pow_smul`) splits multiplication by `f ^ c`.
The property also passes to finite algebras (`TauCeti.HasBoundedPowTorsion.algebraMap_of_finite`),
for instance to a finite product of copies of `R`.

It holds in every noetherian ring (`TauCeti.hasBoundedPowTorsion_of_isNoetherianRing`), and for
every `f` in a valuation ring that is `f`-adically separated
(`TauCeti.hasBoundedPowTorsion_of_valuationRing`), for instance for `p` in the valuation ring
`O_C` of a complete algebraically closed extension `C` of `ℚ_p`, which is not noetherian. There
the torsion submodule of a finitely generated module is finitely generated
(`Submodule.finite_torsion_of_valuationRing`), hence killed by one nonzero element, which divides
a power of `f`.

This is the form in which the Artin–Rees property is transported along a bounded isogeny in
Bhatt–Morrow–Scholze's proof that `W_r(O_C)` is coherent: the ghost map embeds `W_r(O_C)` into
`O_C ^ r` with cokernel killed by a power of `p`, and the Artin–Rees property of `(p)` in `O_C ^ r`
is carried back to `W_r(O_C)`. Their Lemma 3.28 asserts that the Artin–Rees property itself is
invariant under such maps between `f`-torsion-free rings; the proof given there rests on the
remark that the Artin–Rees property does not depend on bounded `f`-torsion, which is exactly what
the bounded power torsion property makes precise. Whether the Artin–Rees property for all
finitely generated modules transfers without it is not addressed here.

## Main definitions

* `TauCeti.HasBoundedPowTorsion f`: every finitely generated module has `f`-power torsion killed
  by a single power of `f`.

## Main results

* `TauCeti.HasBoundedPowTorsion.isArtinRees`: bounded power torsion implies the Artin–Rees
  property of `(f)`.
* `TauCeti.hasBoundedPowTorsion_algebraMap_iff`: bounded power torsion is invariant under an
  injective ring map whose cokernel is killed by a power of `f`.
* `TauCeti.pow_smul_eq_zero_of_one_tmul_eq_zero`: for such a map, `f ^ c` kills the kernel of
  `N → S ⊗[R] N`.
* `TauCeti.HasBoundedPowTorsion.algebraMap_of_finite`: bounded power torsion passes to finite
  algebras.
* `TauCeti.HasBoundedPowTorsion.of_quotient`: bounded power torsion lifts from `R ⧸ I` to `R` if a
  power of `f` kills `I`.
* `TauCeti.hasBoundedPowTorsion_of_isNoetherianRing`,
  `TauCeti.hasBoundedPowTorsion_of_valuationRing`: noetherian rings and `f`-adically separated
  valuation rings have bounded power torsion.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 3.28 and the proof of Proposition 3.24.
-/

public section

universe u v

open Ideal TensorProduct

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- An element `f` of `R` has *bounded power torsion* if for every finitely generated `R`-module
`N` the `f`-power torsion of `N` is killed by a single power of `f`: there is `c` such that
`f ^ k • y = 0` for some `k` implies `f ^ c • y = 0`. Every element of a noetherian ring has
this property; it implies the Artin–Rees property of `(f)`. -/
def HasBoundedPowTorsion (f : R) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
    ∃ c : ℕ, ∀ (y : N) (k : ℕ), f ^ k • y = 0 → f ^ c • y = 0

/-- Unfolds `TauCeti.HasBoundedPowTorsion`; use it to establish the property from modules in the
universe of `R`. -/
theorem hasBoundedPowTorsion_iff (f : R) :
    HasBoundedPowTorsion f ↔ ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      ∃ c : ℕ, ∀ (y : N) (k : ℕ), f ^ k • y = 0 → f ^ c • y = 0 :=
  Iff.rfl

/-- If `f` has bounded power torsion, then the `f`-power torsion of every finitely generated
module, in any universe, is killed by a single power of `f`. -/
theorem HasBoundedPowTorsion.exists_pow_smul_eq_zero {f : R} (hf : HasBoundedPowTorsion f)
    (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    ∃ c : ℕ, ∀ (y : N) (k : ℕ), f ^ k • y = 0 → f ^ c • y = 0 := by
  -- Transport to a module in the universe of `R`, along `Shrink.{u} N ≃ₗ[R] N`.
  have : Small.{u} N := Module.Finite.small.{u} R N
  let e := Shrink.linearEquiv.{u} R N
  obtain ⟨c, hc⟩ := hf (Shrink.{u} N)
  refine ⟨c, fun y k hy ↦ e.symm.injective ?_⟩
  rw [map_smul, map_zero]
  exact hc _ k (by rw [← map_smul, hy, map_zero])

/-- **Bounded power torsion implies Artin–Rees.** If `f` has bounded power torsion, then the
principal ideal `(f)` has the Artin–Rees property. -/
theorem HasBoundedPowTorsion.isArtinRees {f : R} (hf : HasBoundedPowTorsion f) :
    (span {f}).IsArtinRees := by
  refine (isArtinRees_iff _).mpr fun N _ _ _ M _ n ↦ ?_
  obtain ⟨e, he⟩ := hf (N ⧸ M)
  refine ⟨n + e, fun x hx ↦ ?_⟩
  obtain ⟨hxN, hxM⟩ := hx
  rw [span_singleton_pow, Submodule.ideal_span_singleton_smul] at hxN ⊢
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxN
  -- The class of `y` in `N ⧸ M` is `f`-power torsion, so `f ^ e • y ∈ M`.
  have hy : f ^ e • y ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact he _ (n + e) (by rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero])
  rw [pow_add, mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hy

/-- Every element of a noetherian ring has bounded power torsion: the submodules killed by
`f ^ k` form an increasing chain in a noetherian module, which stabilizes. -/
theorem hasBoundedPowTorsion_of_isNoetherianRing [IsNoetherianRing R] (f : R) :
    HasBoundedPowTorsion f := by
  intro N _ _ _
  let chain : ℕ →o Submodule R N :=
    ⟨fun k ↦ Submodule.torsionBy R N (f ^ k), fun i j hij ↦
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow f hij)⟩
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨c, fun y k hy ↦ ?_⟩
  have hyk : y ∈ chain k := Submodule.mem_torsionBy_iff _ _ |>.mpr hy
  rcases le_total c k with hck | hkc
  · exact (Submodule.mem_torsionBy_iff _ _).mp ((hc k hck).ge hyk)
  · exact (Submodule.mem_torsionBy_iff _ _).mp (chain.monotone hkc hyk)

/-- **Bounded power torsion passes to finite algebras.** If `f` has bounded power torsion in `R`
and `S` is a finite `R`-algebra, then the image of `f` has bounded power torsion in `S`: a finitely
generated `S`-module is a finitely generated `R`-module. -/
theorem HasBoundedPowTorsion.algebraMap_of_finite {S : Type v} [CommRing S] [Algebra R S]
    [Module.Finite R S] {f : R} (hf : HasBoundedPowTorsion f) :
    HasBoundedPowTorsion (algebraMap R S f) := by
  intro N _ _ _
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite R N := .trans S N
  obtain ⟨c, hc⟩ := hf.exists_pow_smul_eq_zero N
  refine ⟨c, fun y k hy ↦ ?_⟩
  rw [← map_pow, algebraMap_smul] at hy ⊢
  exact hc y k hy

/-- Let `I` be an ideal of `R` killed by a power of `f`. If the class of `f` in `R ⧸ I` has bounded
power torsion, then so has `f`. -/
theorem HasBoundedPowTorsion.of_quotient {I : Ideal R} {f : R} {c : ℕ}
    (hI : ∀ x ∈ I, f ^ c * x = 0) (hf : HasBoundedPowTorsion (Ideal.Quotient.mk I f)) :
    HasBoundedPowTorsion f := by
  intro N _ _ _
  have : Module.Finite (R ⧸ I) (N ⧸ (I • ⊤ : Submodule R N)) := .of_restrictScalars_finite R _ _
  obtain ⟨e, he⟩ := hf (N ⧸ (I • ⊤ : Submodule R N))
  refine ⟨c + e, fun y k hy ↦ ?_⟩
  -- `f ^ e • y` lies in `I • N`, which `f ^ c` kills.
  have hmem : f ^ e • y ∈ (I • ⊤ : Submodule R N) := by
    have h := he (Submodule.Quotient.mk y) k (by
      rw [← map_pow, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← Submodule.Quotient.mk_smul,
        hy, Submodule.Quotient.mk_zero])
    rwa [← map_pow, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at h
  rw [pow_add, mul_smul]
  generalize f ^ e • y = z at hmem ⊢
  induction hmem using Submodule.smul_induction_on' with
  | smul r hr n _ => rw [smul_smul, hI r hr, zero_smul]
  | add x _ y _ hx hy => rw [smul_add, hx, hy, add_zero]

section Isogeny

variable {S : Type v} [CommRing S] [Algebra R S] {f : R} {c : ℕ}

/-- **Bounded power torsion along a bounded isogeny, upwards.** If `f` has bounded power torsion
in `R` and `f ^ c` carries `S` into the image of `R`, then the image of `f` has bounded power
torsion in `S`. -/
theorem HasBoundedPowTorsion.algebraMap_of_pow_smul_mem_range (hf : HasBoundedPowTorsion f)
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S)) :
    HasBoundedPowTorsion (algebraMap R S f) := by
  classical
  intro N _ _ _
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := S) (M := N)
  -- The `R`-span of the generators is a finitely generated `R`-module containing `f ^ c • N`.
  let N₀ := Submodule.span R (G : Set N)
  have : Module.Finite R N₀ := Module.Finite.span_finset R G
  have hN₀ (y : N) : f ^ c • y ∈ N₀ := by
    obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.mp (hG ▸ Submodule.mem_top (x := y))
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    obtain ⟨r, hr⟩ := hc (a i)
    rw [← smul_assoc, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hi)
  obtain ⟨e, he⟩ := hf.exists_pow_smul_eq_zero N₀
  refine ⟨e + c, fun y k hy ↦ ?_⟩
  rw [← map_pow, algebraMap_smul] at hy ⊢
  let y₀ : N₀ := ⟨f ^ c • y, hN₀ y⟩
  have hy₀ : f ^ e • y₀ = 0 :=
    he y₀ k (Subtype.ext (by simp [y₀, smul_comm (f ^ k) (f ^ c) y, hy]))
  simpa [y₀, pow_add, mul_smul] using congrArg Subtype.val hy₀

/-- If `algebraMap R S` is injective and `f ^ c` carries `S` into the image of `R`, then there is
an `R`-linear map `σ : S → R` with `algebraMap R S (σ s) = f ^ c • s`: it sends `s` to the unique
preimage of `f ^ c • s`. -/
theorem exists_linearMap_algebraMap_apply_eq_pow_smul (hinj : Function.Injective (algebraMap R S))
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S)) :
    ∃ σ : S →ₗ[R] R, ∀ s : S, algebraMap R S (σ s) = f ^ c • s := by
  choose σf hσf using hc
  exact ⟨{ toFun := σf
           map_add' a b := hinj <| by rw [map_add, hσf, hσf, hσf, smul_add]
           map_smul' r s := hinj <| by
             rw [RingHom.id_apply, smul_eq_mul, map_mul, hσf, hσf, smul_comm, Algebra.smul_def r] },
    hσf⟩

/-- If `algebraMap R S` is injective and `f ^ c` carries `S` into the image of `R`, then `f ^ c`
kills the kernel of `N → S ⊗[R] N`, `y ↦ 1 ⊗ y`: composing it with `σ ⊗ N`, for `σ : S → R`
lifting `s ↦ f ^ c • s`, gives multiplication by `f ^ c` on `N`. -/
theorem pow_smul_eq_zero_of_one_tmul_eq_zero {N : Type*} [AddCommGroup N] [Module R N]
    (hinj : Function.Injective (algebraMap R S))
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S)) {y : N}
    (hy : (1 : S) ⊗ₜ[R] y = 0) : f ^ c • y = 0 := by
  obtain ⟨σ, hσf⟩ := exists_linearMap_algebraMap_apply_eq_pow_smul hinj hc
  have hσ : σ 1 = f ^ c := hinj <| (hσf 1).trans <| by rw [Algebra.smul_def, mul_one, map_pow]
  have h := congrArg (fun z ↦ TensorProduct.lid R N (σ.rTensor N z)) hy
  simpa only [LinearMap.rTensor_tmul, hσ, TensorProduct.lid_tmul, map_zero] using h

/-- **Bounded power torsion along a bounded isogeny, downwards.** If `algebraMap R S` is injective,
`f ^ c` carries `S` into the image of `R`, and the image of `f` has bounded power torsion in `S`,
then `f` has bounded power torsion in `R`. -/
theorem HasBoundedPowTorsion.of_algebraMap (hinj : Function.Injective (algebraMap R S))
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S))
    (hf : HasBoundedPowTorsion (algebraMap R S f)) : HasBoundedPowTorsion f := by
  intro N _ _ _
  obtain ⟨e, he⟩ := hf.exists_pow_smul_eq_zero (S ⊗[R] N)
  refine ⟨c + e, fun y k hy ↦ ?_⟩
  have hk : algebraMap R S f ^ k • ((1 : S) ⊗ₜ[R] y) = 0 := by
    rw [← map_pow, algebraMap_smul, smul_tmul', smul_tmul, hy, tmul_zero]
  have h0 : (1 : S) ⊗ₜ[R] (f ^ e • y) = 0 := by
    rw [← smul_tmul, ← algebraMap_smul S (f ^ e), map_pow, ← smul_tmul']
    exact he _ k hk
  rw [pow_add, mul_smul]
  exact pow_smul_eq_zero_of_one_tmul_eq_zero hinj hc h0

/-- **Bounded power torsion is invariant under a bounded isogeny.** If `algebraMap R S` is
injective and `f ^ c` carries `S` into the image of `R`, then the image of `f` has bounded power
torsion in `S` if and only if `f` has bounded power torsion in `R`. Combined with
`TauCeti.HasBoundedPowTorsion.isArtinRees`, the Artin–Rees property of `(f)` in `R` follows from
bounded power torsion in `S`. -/
theorem hasBoundedPowTorsion_algebraMap_iff (hinj : Function.Injective (algebraMap R S))
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S)) :
    HasBoundedPowTorsion (algebraMap R S f) ↔ HasBoundedPowTorsion f :=
  ⟨.of_algebraMap hinj hc, (·.algebraMap_of_pow_smul_mem_range hc)⟩

end Isogeny

section ValuationRing

variable [IsDomain R] [ValuationRing R]

/-- **Bounded power torsion over a valuation ring.** In an `f`-adically separated valuation ring,
`f` has bounded power torsion. This applies to `p` in the valuation ring `O_C` of a complete
algebraically closed extension `C` of `ℚ_p`, which is not noetherian. -/
theorem hasBoundedPowTorsion_of_valuationRing (f : R) [IsHausdorff (span {f}) R] :
    HasBoundedPowTorsion f := by
  intro N _ _ _
  let T := Submodule.torsion R N
  -- A finitely generated torsion module is killed by a nonzero `a`, and `a ∣ f ^ n`.
  obtain ⟨a, ha, haT⟩ :=
    Module.IsTorsion'.exists_isTorsionBy_of_finite (Submodule.torsion_isTorsion (R := R) (M := N))
  obtain ⟨n, b, hb⟩ := PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := f)
    (nonZeroDivisors.ne_zero ha)
  by_cases hf : f = 0
  · exact ⟨1, fun y _ _ ↦ by simp [hf]⟩
  refine ⟨n, fun y k hy ↦ ?_⟩
  have hyT : y ∈ T := ⟨⟨f ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hf)⟩, hy⟩
  have h := congrArg Subtype.val (@haT ⟨y, hyT⟩)
  rw [hb, mul_comm, mul_smul]
  simp only [Submodule.coe_smul, Submodule.coe_zero] at h
  rw [h, smul_zero]

end ValuationRing

end TauCeti
