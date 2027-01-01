/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Length

/-!
# Lengths of kernels and power torsion

The kernel of a composite sits in a short exact sequence with the kernel of the first map
and the intersection of its image with the kernel of the second. Iterating the resulting
length bound controls power torsion by the first torsion layer, even when the ambient module
has infinite length; the same holds for the power torsion inside a submodule
(`Submodule.isFiniteLength_inf_torsionBy_pow`). For a scalar `r` on a module of finite length, the
kernel `M[r]` and the cokernel `M ⧸ rM` of multiplication by `r` have the same length
(`TauCeti.length_quotSMulTop_eq_length_torsionBy`). Comparisons of quotient lengths along a linear
map are also recorded: by a preimage, for the ambient modules and for two submodules, with the case
of equality for the latter, and modulo torsion along a surjection.

The scalar-power estimate is used in the length argument for the minus part of the wild
kernel in Levent Alpöge's Riemann hypothesis formalization (`UpperTheory.V.Odd.StickBound`,
`Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean`).
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The extra length in the kernel of `g ∘ f`, beyond that of `ker f`, is the length
of the part of `ker g` in the image of `f`. -/
theorem length_ker_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) =
      Module.length R (ker f) + Module.length R ↥(ker g ⊓ range f) := by
  have h := (f.submoduleComap (ker g)).length_eq_length_ker_add_length_range
  rw [ker_submoduleComap, range_submoduleComap, ← ker_comp,
    (Submodule.submoduleOfEquivOfLe (ker_le_ker_comp f g)).length_eq,
    (Submodule.submoduleOfEquivInf (range f) (ker g)).length_eq] at h
  exact h

/-- The kernel of a composite has length at most the sum of the two kernel lengths. -/
theorem length_ker_comp_le (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) ≤ Module.length R (ker f) + Module.length R (ker g) := by
  rw [f.length_ker_comp g]
  exact add_le_add le_rfl (Submodule.length_mono inf_le_left)

/-- If `p` is the preimage of `q` under `f`, then `M ⧸ p` is no longer than `N ⧸ q`. -/
theorem length_quotient_le_of_comap_eq (f : M →ₗ[R] N) {p : Submodule R M}
    {q : Submodule R N} (h : q.comap f = p) :
    Module.length R (M ⧸ p) ≤ Module.length R (N ⧸ q) := by
  subst h
  exact Module.length_le_of_injective (Submodule.mapQ _ _ f le_rfl)
    (ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]))

end LinearMap

namespace Module.End

/-- The kernel of the `n`th iterate has length at most `n` times the length of the kernel
of the original endomorphism. The ambient module need not have finite length. -/
theorem length_ker_pow_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : End R M) (n : ℕ) :
    Module.length R (LinearMap.ker (f ^ n)) ≤ n * Module.length R (LinearMap.ker f) := by
  induction n with
  | zero => simp [subsingleton_iff]
  | succ n ih =>
    rw [pow_succ', mul_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact ((f ^ n).length_ker_comp_le f).trans (add_le_add ih le_rfl)

end Module.End

namespace Submodule

section ComapComap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a linear map `f`, the length of `f⁻¹(Q) ⧸ (f⁻¹(Q) ⊓ f⁻¹(P))` is at most that of
`Q ⧸ (Q ⊓ P)`. -/
theorem length_quotient_comap_comap_le (f : N →ₗ[R] M) (P Q : Submodule R M) :
    Module.length R (Q.comap f ⧸ (P.comap f).comap (Q.comap f).subtype) ≤
      Module.length R (Q ⧸ P.comap Q.subtype) := by
  refine (f.submoduleComap Q).length_quotient_le_of_comap_eq ?_
  ext x
  simp

/-- For `P ≤ Q` with `Q ⧸ P` of finite length, the quotient `f⁻¹(Q) ⧸ f⁻¹(P)` has the length of
`Q ⧸ P` exactly when `Q ≤ P + f(N)`. -/
theorem length_quotient_comap_comap_eq_iff (f : N →ₗ[R] M) {P Q : Submodule R M} (hPQ : P ≤ Q)
    (h : Module.length R (Q ⧸ P.comap Q.subtype) ≠ ⊤) :
    Module.length R (Q.comap f ⧸ (P.comap f).comap (Q.comap f).subtype) =
      Module.length R (Q ⧸ P.comap Q.subtype) ↔ Q ≤ P ⊔ LinearMap.range f := by
  let φ : Q.comap f →ₗ[R] Q ⧸ P.comap Q.subtype := (P.comap Q.subtype).mkQ ∘ₗ f.submoduleComap Q
  have hker : LinearMap.ker φ = (P.comap f).comap (Q.comap f).subtype := by
    ext x
    simp [φ]
  rw [← hker, φ.quotKerEquivRange.length_eq,
    ← Module.length_top (R := R) (M := Q ⧸ P.comap Q.subtype)]
  trans LinearMap.range φ = ⊤
  · exact ⟨eq_of_le_of_length_eq le_top (ne_top_of_le_ne_top h
      (Module.length_le_of_injective _ (subtype_injective _))), fun h ↦ by rw [h]⟩
  rw [LinearMap.range_eq_top]
  constructor
  · intro hφ b hb
    obtain ⟨x, hx⟩ := hφ (Submodule.Quotient.mk ⟨b, hb⟩)
    have hx' : f x - b ∈ P := by simpa [φ, Submodule.Quotient.eq] using hx
    exact mem_sup.2 ⟨-(f x - b), P.neg_mem hx', f x, ⟨x, rfl⟩, by abel⟩
  · intro hle y
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := mem_sup.1 (hle hb)
    refine ⟨⟨x, by simpa using Q.sub_mem hb (hPQ ha)⟩, ?_⟩
    simpa [φ, Submodule.Quotient.eq] using ha

end ComapComap

/-- The elements killed by `a ^ n` have length at most `n` times the length of the elements
killed by `a`, with lengths measured in `ℕ∞`. -/
theorem length_torsionBy_pow_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (n : ℕ) :
    Module.length R (torsionBy R M (a ^ n)) ≤ n * Module.length R (torsionBy R M a) := by
  have hker (r : R) : LinearMap.ker (algebraMap R (Module.End R M) r) = torsionBy R M r := by
    ext x
    simp [LinearMap.mem_ker, mem_torsionBy_iff]
  rw [← hker, ← hker, map_pow]
  exact Module.End.length_ker_pow_le _ n

/-- If the vectors of a submodule `S` killed by `a` have finite length, then so do those killed by
`a ^ n`, for every `n`. Neither `S` nor the ambient module need have finite length. -/
theorem isFiniteLength_inf_torsionBy_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} {a : R} (h : IsFiniteLength R ↥(S ⊓ torsionBy R M a)) (n : ℕ) :
    IsFiniteLength R ↥(S ⊓ torsionBy R M (a ^ n)) := by
  -- The vectors of `S` killed by `b` are the `b`-torsion of the module `S`.
  have hlen (b : R) : Module.length R ↥(S ⊓ torsionBy R M b) = Module.length R (torsionBy R S b) :=
    (((LinearEquiv.ofEq _ _
      (LinearMap.comap_torsionBy_of_injective S.subtype_injective b)).symm.trans
        (submoduleOfEquivInf (torsionBy R M b) S)).length_eq).symm
  rw [← Module.length_ne_top_iff, hlen] at h ⊢
  exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _) h)
    (length_torsionBy_pow_le a n)

/-- A submodule of the `a ^ n`-torsion can be bounded using the `a`-torsion of the ambient
module; the ambient module itself need not be torsion. -/
theorem length_le_mul_length_torsionBy_of_le {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (P : Submodule R M) {a : R} {n : ℕ}
    (hP : P ≤ torsionBy R M (a ^ n)) :
    Module.length R P ≤ n * Module.length R (torsionBy R M a) :=
  (length_mono hP).trans (length_torsionBy_pow_le a n)

/-- If `f` is surjective and `C' • f x = 0` implies `C • x = 0`, then `M` modulo its
`C`-torsion is no longer than `N` modulo its `C'`-torsion. -/
theorem length_quotient_torsionBy_le_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {C C' : R} (h : ∀ x, C' • f x = 0 → C • x = 0) :
    Module.length R (M ⧸ torsionBy R M C) ≤ Module.length R (N ⧸ torsionBy R N C') := by
  rw [← f.length_quotient_comap_of_surjective hf (torsionBy R N C')]
  exact TauCeti.length_quotient_anti fun x hx ↦
    (mem_torsionBy_iff _ _).2 (h x ((mem_torsionBy_iff _ _).1 (mem_comap.1 hx)))

end Submodule

namespace TauCeti

open _root_.Submodule

open scoped Pointwise

/-- **The kernel and the cokernel of a scalar on a module of finite length have the same length**:
`length (M ⧸ rM) = length M[r]` when `M` has finite length. -/
theorem length_quotSMulTop_eq_length_torsionBy {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (hM : Module.length R M ≠ ⊤) :
    Module.length R (QuotSMulTop r M) = Module.length R (torsionBy R M r) := by
  have hrange : LinearMap.range (DistribSMul.toLinearMap R M r) = r • ⊤ := by
    rw [pointwise_smul_def, Submodule.map_top]
  have hker : LinearMap.ker (DistribSMul.toLinearMap R M r) = torsionBy R M r := by
    ext x
    simp [mem_torsionBy_iff]
  rw [← (quotEquivOfEq _ _ hrange).length_eq,
    LinearMap.length_quotient_range_eq_length_ker _ hM, hker]

end TauCeti
