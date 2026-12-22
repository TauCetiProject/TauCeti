/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Colon

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.DualNumber.Map
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Tangent-space Nakayama criterion for colon ideals

Let `x : S →ₐ[V] V` be a `V`-algebra augmentation of a `V`-algebra `S` (hence a retraction of the
structure map `V → S`), and let `o : S →ₐ[V] k` be the `k`-valued point obtained by composing `x`
with `V → k`.

When `(RingHom.ker o).IsPrime` and `RingHom.ker x ⧸ I` (written as
`Submodule.map I.mkQ (RingHom.ker x)`) is a finite `S`-module (for example when `S` is of finite
type over `V`), if every dual-number lift of `o` killing `I` has zero infinitesimal part, then
some `b ∈ I.colon (RingHom.ker x)` satisfies `o b ≠ 0`
(`TauCeti.exists_mem_colon_and_apply_ne_zero_of_tangent`). The proof reduces via
`Ideal.kerLiftAlg` to the integral domain `S ⧸ RingHom.ker o`, uses base change to
`FractionRing (S ⧸ RingHom.ker o)` to produce a nonzero functional on `RingHom.ker x ⧸ I` valued in
`S ⧸ RingHom.ker o`, and lifts it to a dual-number point over `S ⧸ RingHom.ker o`.

## Main results

* `TauCeti.exists_mem_colon_and_apply_ne_zero_of_tangent`: if `RingHom.ker x ⧸ I` is finite over
  `S`, `RingHom.ker o` is prime, and no nonzero tangent vector at `o` kills `I`, then some
  `b ∈ I.colon (RingHom.ker x)` satisfies `o b ≠ 0`.
* `TauCeti.exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType`: the specialization to
  finite-type `V`-algebras `S`.

## Provenance

Adapted and generalized from `New.exists_mem_colon_of_tangent` in `lsernau/grh-lean`
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC;
`grh/src/Lib/General/Algebra/MultivariatePolynomials.lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`) and `leanprover-community/riemann-hypothesis`
(<https://github.com/leanprover-community/riemann-hypothesis>,
`src/Lib/General/Algebra/MultivariatePolynomials.lean`, commit
`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`, with module/import updates in
`dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`, `481bcab76c4f9e841bf6d88b2a21ab93098e69ee`,
`5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and `b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
-/

public section

namespace TauCeti

private theorem exists_mem_colon_and_apply_ne_zero_of_tangent_of_isDomain {V S k : Type*}
    [CommSemiring V] [CommRing S] [Algebra V S] [CommRing k] [IsDomain k] [Algebra V k]
    {x : S →ₐ[V] V} {o : S →ₐ[V] k} (ho : (Algebra.ofId V k).comp x = o) {I : Ideal S}
    (hI : I ≤ RingHom.ker (x : S →+* V))
    [Module.Finite S (Submodule.map I.mkQ (RingHom.ker (x : S →+* V)))]
    (h_tan : ∀ w : S →ₐ[V] DualNumber k, (∀ s : S, (w s).fst = o s) →
      I ≤ RingHom.ker (w : S →+* DualNumber k) → ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (RingHom.ker (x : S →+* V)), o b ≠ 0 := by
  let M : Submodule S (S ⧸ I) := Submodule.map I.mkQ (RingHom.ker (x : S →+* V))
  let K := FractionRing k
  let : Algebra S k := o.toRingHom.toAlgebra
  have h_alg (r : S) : algebraMap S K r = algebraMap k K (o r) := by
    rw [IsScalarTower.algebraMap_apply S k K, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  by_contra! h_colon
  have hnt : Nontrivial (TensorProduct S K M) := not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
    obtain ⟨b, hbo, hbm⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero (M := M) hsub
    have hb_ann : b ∈ M.annihilator := Module.mem_annihilator.mpr hbm
    rw [Submodule.annihilator_map_mkQ_eq_colon] at hb_ann
    exact hbo (by simp [h_alg, h_colon b hb_ann])
  have : Nontrivial (M →ₗ[S] K) :=
    (LinearMap.liftBaseChangeEquiv K).nontrivial_congr.2 ((Module.nontrivial_dual_iff K).2 hnt)
  obtain ⟨l, hl⟩ := exists_ne (0 : M →ₗ[S] K)
  obtain ⟨l₀, hl₀⟩ :=
    o.toRingHom.exists_semilinearMap_ne_zero_of_fractionRing (RingHom.algebraMap_toAlgebra _) l hl
  let q : RingHom.ker (x : S →+* V) →ₗ[S] M :=
    (I.mkQ : S →ₗ[S] S ⧸ I).submoduleMap (RingHom.ker (x : S →+* V))
  have h_kill (s : S) (hs : s ∈ I) : (l₀.comp q) ⟨s, hI hs⟩ = 0 := by
    have hq0 : q ⟨s, hI hs⟩ = 0 := Subtype.ext <| by
      dsimp only [q]
      rw [LinearMap.submoduleMap_coe_apply]
      simp [Ideal.Quotient.eq_zero_iff_mem, hs]
    simp only [LinearMap.comp_apply, hq0, map_zero]
  have h_snd : ∀ a : S, (tangentDualLift ho (l₀.comp q) a).snd = 0 :=
    h_tan (tangentDualLift ho (l₀.comp q)) (tangentDualLift_fst ho (l₀.comp q))
      (le_ker_tangentDualLift ho hI (l₀.comp q) h_kill)
  refine hl₀ (LinearMap.ext fun m ↦ ?_)
  obtain ⟨⟨a, ha⟩, rfl⟩ :=
    (I.mkQ : S →ₗ[S] S ⧸ I).submoduleMap_surjective (RingHom.ker (x : S →+* V)) m
  rw [LinearMap.zero_apply, ← LinearMap.comp_apply (f := l₀) (g := q)]
  exact (tangentDualLift_snd_of_mem_ker ho (l₀.comp q) ha).symm.trans (h_snd a)

/-- **Nakayama's lemma in tangent form.** Let `x : S →ₐ[V] V` be a `V`-algebra augmentation of a
`V`-algebra `S` (hence a retraction of `V → S`), `o : S →ₐ[V] k` the point given by `x` composed
with `V → k` into a commutative ring `k` such that `RingHom.ker o` is prime, and
`I ≤ RingHom.ker x` an ideal such that `RingHom.ker x ⧸ I` is a finite `S`-module. If every
`V`-algebra lift `w : S →ₐ[V] DualNumber k` of `o` that kills `I` has zero infinitesimal part,
then some `b ∈ I.colon (RingHom.ker x)` satisfies `o b ≠ 0`. -/
theorem exists_mem_colon_and_apply_ne_zero_of_tangent {V S k : Type*} [CommSemiring V] [CommRing S]
    [Algebra V S] [CommRing k] [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}
    (ho : (Algebra.ofId V k).comp x = o) (h_prime : (RingHom.ker (o : S →+* k)).IsPrime)
    {I : Ideal S}
    (hI : I ≤ RingHom.ker (x : S →+* V))
    [Module.Finite S (Submodule.map I.mkQ (RingHom.ker (x : S →+* V)))]
    (h_tan : ∀ w : S →ₐ[V] DualNumber k, (∀ s : S, (w s).fst = o s) →
      I ≤ RingHom.ker (w : S →+* DualNumber k) → ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (RingHom.ker (x : S →+* V)), o b ≠ 0 := by
  let p := RingHom.ker (o : S →+* k)
  have : p.IsPrime := h_prime
  let q : S →ₐ[V] S ⧸ p := Ideal.Quotient.mkₐ V p
  have hq : (Algebra.ofId V (S ⧸ p)).comp x = q := by
    ext s
    have hdiff : algebraMap V S (x s) - s ∈ p :=
      RingHom.mem_ker.mpr
        (by rw [map_sub, sub_eq_zero]; exact o.apply_algebraMap_eq_of_comp_augmentation ho s)
    simpa [q, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk] using
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hdiff
  let φ : S ⧸ p →ₐ[V] k := Ideal.kerLiftAlg o
  let liftMap : DualNumber (S ⧸ p) →ₐ[V] DualNumber k := φ.dualNumberMap
  have h_tan_q : ∀ w : S →ₐ[V] DualNumber (S ⧸ p), (∀ s : S, (w s).fst = q s) →
      I ≤ RingHom.ker (w : S →+* DualNumber (S ⧸ p)) → ∀ s : S, (w s).snd = 0 := by
    intro w hw_fst hw_ker s
    have hw'_fst (t : S) : ((liftMap.comp w) t).fst = o t := by
      simp only [AlgHom.comp_apply, liftMap, AlgHom.dualNumberMap_fst, hw_fst]
      simp [φ, q, p]
    have hw'_ker : I ≤ RingHom.ker (liftMap.comp w : S →+* DualNumber k) := fun t ht ↦ by
      have hwt : w t = 0 := RingHom.mem_ker.mp (hw_ker ht)
      simp [hwt]
    have h_snd := h_tan (liftMap.comp w) hw'_fst hw'_ker s
    have hφ_snd : φ (w s).snd = 0 := by
      rwa [AlgHom.comp_apply, AlgHom.dualNumberMap_snd] at h_snd
    exact Ideal.kerLiftAlg_injective o (hφ_snd.trans (map_zero _).symm)
  obtain ⟨b, hb_mem, hqb⟩ :=
    exists_mem_colon_and_apply_ne_zero_of_tangent_of_isDomain hq hI h_tan_q
  refine ⟨b, hb_mem, fun hbo ↦ hqb ?_⟩
  simpa [q, p, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] using hbo

/-- **Nakayama's lemma in tangent form** for finite-type algebras. -/
theorem exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType {V S k : Type*}
    [CommSemiring V] [CommRing S] [Algebra V S] [Algebra.FiniteType V S] [CommRing k]
    [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k} (ho : (Algebra.ofId V k).comp x = o)
    (h_prime : (RingHom.ker (o : S →+* k)).IsPrime) {I : Ideal S}
    (hI : I ≤ RingHom.ker (x : S →+* V))
    (h_tan : ∀ w : S →ₐ[V] DualNumber k, (∀ s : S, (w s).fst = o s) →
      I ≤ RingHom.ker (w : S →+* DualNumber k) → ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (RingHom.ker (x : S →+* V)), o b ≠ 0 := by
  have : Module.Finite S (RingHom.ker (x : S →+* V)) := .of_fg x.fg_ker_of_finiteType
  have : Module.Finite S (Submodule.map I.mkQ (RingHom.ker (x : S →+* V))) :=
    .map _ (I.mkQ : S →ₗ[S] S ⧸ I)
  exact exists_mem_colon_and_apply_ne_zero_of_tangent ho h_prime hI h_tan

end TauCeti
