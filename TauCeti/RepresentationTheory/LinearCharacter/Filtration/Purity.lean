/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.NumberTheory.WeilNumber.Pure
public import TauCeti.RepresentationTheory.LinearCharacter.Filtration.Basic

/-!
# The character filtration of a pure representation

Let `ρ` be a representation of a group `G` on a module `U` over a commutative ring `R`, and let
`χ : G →* Rˣ` be a linear character, with character filtration
`U_n = 0 ≤ U_(n-1) ≤ ... ≤ U_0` (`Representation.charFiltration`). Each element `g` of `G` acts
on the graded piece `U_i ⧸ U_(i+1)` by the scalar `χ g ^ i`. So if `ρ g - χ g ^ i` is injective
on an Artinian module `U`, for a single `g`, that graded piece vanishes; for a
finite-dimensional representation over a field, this happens as soon as `χ g ^ i` is not an
eigenvalue of `ρ g`.

Over a field of characteristic zero this combines with purity. Suppose that `ρ g` is pure of
weight `w` relative to `q`, that is every eigenvalue of `ρ g` in an algebraic closure is a Weil
`q`-number of weight `w` (`TauCeti.IsPure`), and that `χ g` is a Weil `q`-number of weight `-2`.
Then `χ g ^ i` has weight `-2 i`, so the graded piece of index `i` vanishes unless `w = -2 i`. If
moreover the filtration is exhaustive, `U_0 = U`, then `U = 0` unless `w = -2 j` for some `j < n`,
and in that case `G` acts on `U` through `χ ^ j`. The conclusion is about the whole action, not
only its semisimplification: purity alone does not exclude a Jordan block, but the exhaustive
filtration with a single nonzero graded piece does.

This is how Fontaine identifies the low-degree `7`-adic cohomology of a smooth proper scheme over
`ℚ` with good reduction everywhere: `g` is a geometric Frobenius at a prime `ℓ ≠ 7` of good
reduction, on which the cyclotomic character takes the value `ℓ⁻¹`, of weight `-2`, and the dual of
the cohomology in degree `m` is pure of weight `-m`. With the filtration exhaustive, the dual
cohomology vanishes for odd `m`, and in degree `2` it is a sum of copies of the cyclotomic
character.

## Main results

* `Representation.charFiltration_succ_eq_of_injective`: if `ρ g - χ g ^ i` is injective on an
  Artinian module, then `U_(i+1) = U_i`.
* `Representation.charFiltration_succ_eq_of_not_hasEigenvalue`: for a finite-dimensional
  representation over a field, the same when `χ g ^ i` is not an eigenvalue of `ρ g`.
* `Representation.charFiltration_succ_eq_of_isPure`: if `ρ g` is pure of weight `w` and `χ g` is a
  Weil number of weight `-2`, then `U_(i+1) = U_i` unless `w = -2 i`.
* `Representation.subsingleton_of_isPure`, `Representation.apply_eq_pow_smul_of_isPure`: with an
  exhaustive filtration, `U = 0` unless `w = -2 j` for some `j < n`, and if `w = -2 j` then `G`
  acts on `U` through `χ ^ j`.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §2.1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2.
-/

public section

open Module TauCeti

namespace Representation

variable {G : Type*} [Group G] {n i : ℕ}

/-! ### Graded pieces and eigenvalues -/

section Artinian

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U] [IsArtinian R U]
  {ρ : Representation R G U} {χ : G →* Rˣ}

/-- If `ρ g - χ g ^ i` is injective on an Artinian module for some `g`, then the graded piece
`U_i ⧸ U_(i+1)` of the character filtration vanishes, as `g` acts on it by `χ g ^ i`. -/
theorem charFiltration_succ_eq_of_injective {g : G}
    (hg : Function.Injective (ρ g - (χ g : R) ^ i • LinearMap.id : End R U)) :
    ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i := by
  refine le_antisymm (charFiltration_succ_le ρ χ n i) fun u hu ↦ ?_
  set N := ρ.charFiltration χ n (i + 1)
  set f : End R U := ρ g - (χ g : R) ^ i • LinearMap.id
  have hN : N ≤ N.comap f := fun x hx ↦
    N.sub_mem (charFiltration_le_comap ρ χ n (i + 1) g hx) (N.smul_mem _ hx)
  -- `f` maps `U_i` into `U_(i+1)`, and is surjective on the Artinian module `U_(i+1)`
  have hfu : f u ∈ N := by simpa [f] using sub_mem_charFiltration_succ hu g
  obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism (f.restrict hN)
    ((LinearMap.injective_restrict_iff hN).2 (LinearMap.ker_eq_bot.2 hg ▸ disjoint_bot_right))
    ⟨f u, hfu⟩
  have hx' : f x = f u := by simpa only [LinearMap.coe_restrict_apply] using congrArg Subtype.val hx
  exact hg hx' ▸ x.property

end Artinian

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ρ : Representation K G V} {χ : G →* Kˣ}

/-- If `χ g ^ i` is not an eigenvalue of `ρ g` for some `g`, then the graded piece
`U_i ⧸ U_(i+1)` of the character filtration of a finite-dimensional representation vanishes. -/
theorem charFiltration_succ_eq_of_not_hasEigenvalue {g : G}
    (hg : ¬End.HasEigenvalue (ρ g) ((χ g : K) ^ i)) :
    ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i := by
  refine charFiltration_succ_eq_of_injective (g := g) ?_
  rw [← LinearMap.ker_eq_bot, ← End.one_eq_id, ← End.eigenspace_def]
  exact not_ne_iff.1 (hg ∘ End.hasEigenvalue_iff.2)

/-! ### Pure representations -/

variable [Algebra ℚ K] {g : G} {q : ℝ} {w : ℤ}

/-- If `ρ g` is pure of weight `w` relative to `q` and `χ g` is a Weil `q`-number of weight
`-2`, then the graded piece `U_i ⧸ U_(i+1)` of the character filtration vanishes unless
`w = -2 i`. -/
theorem charFiltration_succ_eq_of_isPure (hρ : IsPure q w (ρ g))
    (hχ : IsWeilNumber q (-2) (χ g : K)) (hi : w ≠ -2 * i) :
    ρ.charFiltration χ n (i + 1) = ρ.charFiltration χ n i :=
  charFiltration_succ_eq_of_not_hasEigenvalue fun h ↦
    hi (by linear_combination (hρ.isWeilNumber_of_hasEigenvalue h).unique (hχ.pow i))

/-- Let `ρ g` be pure of weight `w` relative to `q`, and `χ g` a Weil `q`-number of weight `-2`.
If the character filtration is exhaustive, `U_0 = U`, and `w ≠ -2 i` for every `i < n`, then
`U = 0`. This applies when `w` is odd. -/
theorem subsingleton_of_isPure (hρ : IsPure q w (ρ g)) (hχ : IsWeilNumber q (-2) (χ g : K))
    (hU : ρ.charFiltration χ n 0 = ⊤) (hw : ∀ i < n, w ≠ -2 * i) : Subsingleton V :=
  subsingleton_of_forall_charFiltration_succ_eq hU fun i hi ↦
    charFiltration_succ_eq_of_isPure hρ hχ (hw i hi)

/-- Let `ρ g` be pure of weight `-2 j` relative to `q`, and `χ g` a Weil `q`-number of weight
`-2`. If the character filtration is exhaustive, `U_0 = U`, then `G` acts on `U` through `χ ^ j`.
-/
theorem apply_eq_pow_smul_of_isPure {j : ℕ} (hρ : IsPure q (-2 * j) (ρ g))
    (hχ : IsWeilNumber q (-2) (χ g : K)) (hU : ρ.charFiltration χ n 0 = ⊤) (h : G) (u : V) :
    ρ h u = (χ h : K) ^ j • u :=
  apply_eq_pow_smul_of_forall_charFiltration_succ_eq hU
    (fun i _ hij ↦ charFiltration_succ_eq_of_isPure hρ hχ (by omega)) h u

end Field

end Representation
