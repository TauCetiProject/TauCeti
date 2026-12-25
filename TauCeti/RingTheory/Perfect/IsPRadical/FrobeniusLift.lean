/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.CharP.Frobenius.Nilpotent
import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# Factoring powers of Frobenius through `p`-radical ring maps

Let `φ : A →+* B` be a `p`-radical ring map (Mathlib's `IsPRadical`) with `p = 0` in `A`, and let
`S` be a finitely generated subring of `B`. Although there may be no single exponent `n` with
`b ^ p ^ n` in the image of `φ` for all `b : B`, on `S` the exponent can be chosen uniformly, and
the choice of preimages can be made multiplicative and additive: there is a ring map `g : S →+* A`
such that `φ ∘ g` is the inclusion of `S` followed by a power of Frobenius
(`IsPRadical.exists_ringHom_comp_eq_pow`). This is how descent along `φ` is reduced to descent along
powers of Frobenius, without finiteness assumptions on `φ`.

The map `g` is first defined on a polynomial ring over `ℤ` surjecting onto `S`; the finitely many
relations are sent to elements of the kernel of `φ`, which is nil, so a further power of Frobenius
kills them (`RingHom.exists_le_ker_iterateFrobenius_comp`).
-/

public section

namespace TauCeti

/-- Let `φ : A →+* B` be a `p`-radical ring map with `p = 0` in `A`. On a finitely generated
subring `S` of `B`, some power of Frobenius lifts to a ring map `g : S →+* A`, in the sense that
`φ (g s) = s ^ p ^ n` for all `s : S`. -/
theorem _root_.IsPRadical.exists_ringHom_comp_eq_pow {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0) [IsPRadical φ p]
    (S : Subalgebra ℤ B) (hS : S.FG) :
    ∃ (n : ℕ) (g : S →+* A), ∀ s : S, φ (g s) = (s : B) ^ p ^ n := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · -- if `B = 0` then `1` is nilpotent in `A`
    have : (1 : A) ∈ nilradical A := pNilradical_le_nilradical (IsPRadical.ker_le φ p
      (Subsingleton.elim (φ 1) 0))
    have hA' : Subsingleton A := by
      obtain ⟨k, hk⟩ := this
      exact subsingleton_of_zero_eq_one (by simpa using hk.symm)
    refine ⟨0, ⟨⟨⟨fun _ ↦ 0, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩, fun s ↦ Subsingleton.elim _ _⟩
  have hBp : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by simpa using congrArg φ hA)
  have : Nontrivial A := φ.domain_nontrivial
  have hAp : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hA
  have hAe : ExpChar A p := .prime hp.out
  have : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hS
  obtain ⟨d, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  -- a common exponent for the generators
  obtain ⟨N, a, ha⟩ := IsPRadical.pow_mem_of_finite φ p fun i ↦ (π (.X i) : B)
  let g₀ : MvPolynomial (Fin d) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) a
  have hg₀ (P) : φ (g₀ P) = (π P : B) ^ p ^ N := by
    have : φ.comp g₀ = ((iterateFrobenius B p N).comp S.val.toRingHom).comp π.toRingHom := by
      ext i
      · simp
      · simp [g₀, ha, iterateFrobenius_def]
    exact congr($this P)
  -- the finitely many relations are killed by a further power of Frobenius
  have hker : (RingHom.ker π.toRingHom).FG := (isNoetherianRing_iff_ideal_fg _).mp inferInstance _
  obtain ⟨m, hm⟩ := g₀.exists_le_ker_iterateFrobenius_comp p hp.out.one_lt hker
    fun P hP ↦ pNilradical_le_nilradical <| IsPRadical.ker_le φ p <| RingHom.mem_ker.mpr <| by
      have hP' : π P = 0 := by simpa using RingHom.mem_ker.mp hP
      rw [hg₀, hP', ZeroMemClass.coe_zero, zero_pow (pow_pos hp.out.pos N).ne']
  refine ⟨N + m, RingHom.liftOfSurjective π.toRingHom hπ ⟨_, hm⟩, fun s ↦ ?_⟩
  obtain ⟨P, rfl⟩ := hπ s
  have h := RingHom.liftOfRightInverse_comp_apply π.toRingHom _ (Function.rightInverse_surjInv hπ)
    ⟨_, hm⟩ P
  refine (congrArg φ h).trans ?_
  rw [RingHom.comp_apply, iterateFrobenius_def, map_pow, hg₀, ← pow_mul, ← pow_add]

end TauCeti
