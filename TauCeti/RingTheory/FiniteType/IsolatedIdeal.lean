/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Finiteness.Nakayama.Tangent
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Isolated points of ideals with vanishing Zariski tangent spaces

Let `A` be a commutative algebra of finite type over an algebraically closed field `k`, and let
`I : Ideal A` be an ideal whose Zariski tangent spaces vanish at every `k`-rational point: every
`k`-algebra homomorphism `w : A →ₐ[k] DualNumber k` with `I ≤ RingHom.ker w` has zero
infinitesimal part (`∀ a, (w a).snd = 0`).

Combining the affine Nullstellensatz (`TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical`)
with tangent-space Nakayama (`TauCeti.exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType`),
this file shows that `V(I)` consists of finitely many isolated reduced `k`-rational points:

* `TauCeti.ker_mem_minimalPrimes_of_tangent_eq_zero`: over any field `k`, the kernel of every
  `k`-point `o : A →ₐ[k] k` killing `I` is a minimal prime of `I`.
* `TauCeti.exists_algHom_ker_eq_of_mem_minimalPrimes`, `TauCeti.exists_algHom_ker_eq_of_isPrime`,
  and `TauCeti.mem_minimalPrimes_of_isPrime_of_tangent_eq_zero`: every prime ideal containing `I`
  is the kernel of a `k`-point `o : A →ₐ[k] k` and is a minimal prime of `I`.
* `TauCeti.finite_algHom_of_tangent_eq_zero`: `I` is annihilated by only finitely many `k`-points.
* `TauCeti.existsUnique_algHom_eq_ofId_comp_of_tangent_eq_zero`: every `k`-algebra map from `A`
  into an integral domain killing `I` factors uniquely through one of these `k`-points.
* `TauCeti.isRadical_of_tangent_eq_zero` and `TauCeti.eq_iInf_ker_algHom_of_tangent_eq_zero`: `I`
  is radical and equals the finite intersection of the kernels of its `k`-points.

## Provenance

Adapted and generalized from `grh-lean` (<https://github.com/lsernau/grh-lean>, Apache 2.0,
Copyright 2026 Anthropic, PBC) and `leanprover-community/riemann-hypothesis` (commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`), files
`src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (`New.Variety.eq_comp_structureMap_of_ker_le`)
and `src/Lib/Cohomology/Hodge/FixedPointFormula.lean` (`New.Variety.exists_isCoincidenceSet`).
-/

public section

namespace TauCeti

universe u v w

section GeneralField

variable {k : Type u} {A : Type v}
  [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
the kernel of any `k`-point `o : A →ₐ[k] k` killing `I` is a minimal prime of `I`. -/
theorem ker_mem_minimalPrimes_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0)
    {o : A →ₐ[k] k} (ho : I ≤ RingHom.ker o) :
    RingHom.ker o ∈ I.minimalPrimes := by
  have : (RingHom.ker o).IsPrime := RingHom.ker_isPrime o
  obtain ⟨p, hp, hpo⟩ := Ideal.exists_minimalPrimes_le ho
  obtain ⟨b, hb_colon, hb_ne⟩ := exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType
    (x := o) (o := o) (by simp [Algebra.ofId_self]) (RingHom.ker_isPrime o) ho
    fun w _ hw a ↦ h_tan w hw a
  have heq : RingHom.ker o = p := le_antisymm (fun r hr ↦ by
    have hbr : b * r ∈ p := hp.le (Submodule.mem_colon.mp hb_colon r hr)
    exact (hp.isPrime.mem_or_mem hbr).resolve_left fun hb_p ↦
      hb_ne (RingHom.mem_ker.mp (hpo hb_p))) hpo
  exact heq ▸ hp

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
only finitely many `k`-points of `A` annihilate `I`. -/
theorem finite_algHom_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0) :
    {o : A →ₐ[k] k | I ≤ RingHom.ker o}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing A I).subset ?_).of_finite_image
    (fun o₁ _ o₂ _ h ↦ o₁.eq_of_ker_le_ker h.le)
  rintro _ ⟨o, ho, rfl⟩
  exact ker_mem_minimalPrimes_of_tangent_eq_zero h_tan ho

end GeneralField

section IsolatedIdeal

variable {k : Type u} {A : Type v}
  [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
every minimal prime `p` of `I` is the kernel of a `k`-point `o : A →ₐ[k] k`. -/
theorem exists_algHom_ker_eq_of_mem_minimalPrimes {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0)
    {p : Ideal A} (hp : p ∈ I.minimalPrimes) :
    ∃ o : A →ₐ[k] k, RingHom.ker o = p := by
  have h1 : (1 : A) ∉ p.radical :=
    hp.isPrime.radical.symm ▸ hp.isPrime.ne_top ∘ (Ideal.eq_top_iff_one p).mpr
  obtain ⟨o, hpo, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) p h1
  have hmin := ker_mem_minimalPrimes_of_tangent_eq_zero h_tan (hp.le.trans hpo)
  exact ⟨o, le_antisymm (hmin.2 ⟨hp.isPrime, hp.le⟩ hpo) hpo⟩

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
every prime ideal `q ≥ I` is a minimal prime of `I`. -/
theorem mem_minimalPrimes_of_isPrime_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0)
    {q : Ideal A} [hq : q.IsPrime] (hIq : I ≤ q) :
    q ∈ I.minimalPrimes := by
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
  obtain ⟨o, ho⟩ := exists_algHom_ker_eq_of_mem_minimalPrimes h_tan hp
  have h_max : (RingHom.ker o).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective o fun c ↦ ⟨algebraMap k A c, o.commutes c⟩
  rwa [← h_max.eq_of_le hq.ne_top (ho.symm ▸ hpq), ho]

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
every prime ideal `q ≥ I` is the kernel of a `k`-point `o : A →ₐ[k] k`. -/
theorem exists_algHom_ker_eq_of_isPrime {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0)
    {q : Ideal A} [q.IsPrime] (hIq : I ≤ q) :
    ∃ o : A →ₐ[k] k, RingHom.ker o = q :=
  exists_algHom_ker_eq_of_mem_minimalPrimes h_tan
    (mem_minimalPrimes_of_isPrime_of_tangent_eq_zero h_tan hIq)

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
every `k`-algebra map `φ : A →ₐ[k] D` into an integral domain `D` killing `I` factors uniquely
through a `k`-point `o : A →ₐ[k] k` killing `I`. -/
theorem existsUnique_algHom_eq_ofId_comp_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0)
    {D : Type w} [Ring D] [IsDomain D] [Algebra k D]
    (φ : A →ₐ[k] D) (hIφ : I ≤ RingHom.ker φ) :
    ∃! o : A →ₐ[k] k, I ≤ RingHom.ker o ∧ φ = (Algebra.ofId k D).comp o := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨o, ho⟩ := exists_algHom_ker_eq_of_isPrime h_tan hIφ
  refine ⟨o, ⟨ho.symm ▸ hIφ, o.eq_ofId_comp_of_ker_le ho.le⟩, fun o' ⟨_, ho'⟩ ↦ ?_⟩
  exact (AlgHom.cancel_left (Algebra.ofId k D).injective).mp
    (ho'.symm.trans (o.eq_ofId_comp_of_ker_le ho.le))

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
`I` is radical (equivalently, `A ⧸ I` is reduced). -/
theorem isRadical_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0) :
    I.IsRadical := by
  rw [← Ideal.radical_eq_iff]
  refine le_antisymm (fun r hr ↦ ?_) Ideal.le_radical
  by_contra hrI
  have h_ne_top : I.colon {r} ≠ ⊤ := fun h_top ↦
    hrI (by simpa using Submodule.mem_colon_singleton.mp (h_top.ge (trivial : (1 : A) ∈ ⊤)))
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (I.colon {r}) h_ne_top
  have : m.IsPrime := hm_max.isPrime
  have hIm : I ≤ m :=
    le_trans (fun x hx ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_right r hx)) hm_le
  obtain ⟨o, ho⟩ := exists_algHom_ker_eq_of_isPrime h_tan hIm
  have hr_ker : r ∈ RingHom.ker o := ho ▸ hm_max.isPrime.radical_le_iff.mpr hIm hr
  obtain ⟨b, hb_colon, hb_ne⟩ := exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType
    (x := o) (o := o) (by simp [Algebra.ofId_self]) (RingHom.ker_isPrime o) (ho.symm ▸ hIm)
    fun w _ hw a ↦ h_tan w hw a
  have hb_m : b ∈ m := hm_le (Submodule.mem_colon_singleton.mpr
    (by simpa [smul_eq_mul] using Submodule.mem_colon.mp hb_colon r hr_ker))
  exact hb_ne (RingHom.mem_ker.mp (ho.symm ▸ hb_m))

/-- If every dual-number point `A →ₐ[k] DualNumber k` killing `I` has zero infinitesimal part, then
`I` equals the intersection of the kernels of its `k`-points. -/
theorem eq_iInf_ker_algHom_of_tangent_eq_zero {I : Ideal A}
    (h_tan : ∀ w : A →ₐ[k] DualNumber k, I ≤ RingHom.ker w → ∀ a : A, (w a).snd = 0) :
    I = ⨅ o ∈ {o : A →ₐ[k] k | I ≤ RingHom.ker o}, RingHom.ker (o : A →+* k) := by
  refine le_antisymm (le_iInf₂ fun _ ho ↦ ho) fun r hr ↦ ?_
  rw [← (isRadical_of_tangent_eq_zero h_tan).radical]
  exact (mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k) I r).mpr fun o ho ↦
    RingHom.mem_ker.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr o) ho)

end IsolatedIdeal

end TauCeti
