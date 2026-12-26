/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Length

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.LocalRing.SystemOfParameters.Basic

/-!
# The Hilbert–Samuel function of a quotient of a local ring

For a local ring `(A, 𝔪)` and an ideal `I` of `A`, `I.localQuotientHilbertSamuel n` is the length
over `A` of `A ⧸ (I + 𝔪 ^ (n + 1))`. When `I` is proper, `B = A ⧸ I` is local and this is the
Hilbert–Samuel function `n ↦ ℓ_B(B ⧸ 𝔪_B ^ (n + 1))` of `B`
(`Ideal.localQuotientHilbertSamuel_bot_quotient`). For the unit ideal it vanishes identically.
Indexing by ideals of a fixed ambient local ring keeps the unit ideal in scope and lets the
functions of different ideals of the same ring be compared, which is how they are used to
measure singularities of closed subschemes of a fixed regular ambient space.

The values lie in `ℕ∞` and are finite when `A` is noetherian. The function is monotone in `n` and
antitone in `I`, its value at `n` only depends on `I + 𝔪 ^ (n + 1)`, and for a proper ideal its
value at `0` is `1`. Lengths are taken over the local ring: at a closed point whose residue field
has degree two over a ground field `k`, the value at `0` is still `1`, not `2`.

The function only sees the jets `A ⧸ 𝔪 ^ (n + 1)` of `A`. A ring homomorphism `A → B` into a local
ring that induces isomorphisms `A ⧸ 𝔪 ^ (n + 1) ≃ B ⧸ 𝔪_B ^ (n + 1)` therefore carries the function
of `I` to that of the extended ideal `I B`. In particular a noetherian local ring and its
`𝔪`-adic completion `Â` have the same Hilbert–Samuel functions: the value at `n` of `I` equals that
of `I Â`. This links the Hilbert–Samuel function of a local ring to computations in complete local
rings, such as formal power series rings over a field.

## Main definitions

* `Ideal.localQuotientHilbertSamuel I n`: the length of `A ⧸ (I ⊔ 𝔪 ^ (n + 1))` over `A`.

## Main results

* `Ideal.localQuotientHilbertSamuel_ne_top`: over a noetherian local ring the values are finite.
* `Ideal.localQuotientHilbertSamuel_eq_zero_iff`: a value vanishes exactly for the unit ideal.
* `Ideal.localQuotientHilbertSamuel_zero`: the value at `0` of a proper ideal is `1`.
* `Ideal.localQuotientHilbertSamuel_bot_quotient`: for a proper ideal `I`, the function of `I` is
  the Hilbert–Samuel function of the local ring `A ⧸ I`.
* `Ideal.localQuotientHilbertSamuel_map_of_surjective`: a ring homomorphism `A → B` of local rings
  inducing an isomorphism `A ⧸ 𝔪 ^ (n + 1) ≃ B ⧸ 𝔪_B ^ (n + 1)` preserves the value at `n`.
* `Ideal.localQuotientHilbertSamuel_map_algebraMap_adicCompletion`: completion preserves the
  Hilbert–Samuel function of every ideal of a noetherian local ring.
* `TauCeti.exists_localQuotientHilbertSamuel_bot_le_mul_of_ringKrullDim_le_one`: in Krull
  dimension at most one the Hilbert–Samuel function grows at most linearly.
* `TauCeti.isRegularLocalRing_and_ringKrullDim_eq_two_of_localQuotientHilbertSamuel`: a
  noetherian local ring with the Hilbert–Samuel function of a regular surface point is regular of
  dimension two.

## References

* Edward Bierstone and Pierre D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997), 207–302,
  Remarks 1.3, pp. 213–214, and Corollary 3.20, p. 239.
* H. Matsumura, *Commutative Ring Theory*, §13.
* The length criterion for regularity adapts
  [QPainleve's Hilbert function criterion](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/RingTheory/AdicCompletion/HilbertFunction.lean)
  (Apache-2.0) to local rings of arbitrary characteristic.
-/

public section

namespace Ideal

open IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- The Hilbert–Samuel function of the quotient of a local ring `(A, 𝔪)` by an ideal `I`: its
value at `n` is the length over `A` of `A ⧸ (I + 𝔪 ^ (n + 1))`. It vanishes for `I = ⊤`; for a
proper ideal it is the Hilbert–Samuel function of the local ring `A ⧸ I`. -/
noncomputable def localQuotientHilbertSamuel (I : Ideal A) (n : ℕ) : ℕ∞ :=
  Module.length A (A ⧸ (I ⊔ maximalIdeal A ^ (n + 1)))

theorem localQuotientHilbertSamuel_def (I : Ideal A) (n : ℕ) :
    I.localQuotientHilbertSamuel n = Module.length A (A ⧸ (I ⊔ maximalIdeal A ^ (n + 1))) :=
  (rfl)

/-- The Hilbert–Samuel function of the zero ideal is that of the local ring itself. -/
theorem localQuotientHilbertSamuel_bot (n : ℕ) :
    (⊥ : Ideal A).localQuotientHilbertSamuel n =
      Module.length A (A ⧸ maximalIdeal A ^ (n + 1)) := by
  rw [localQuotientHilbertSamuel_def, bot_sup_eq]

/-- A value of the Hilbert–Samuel function vanishes exactly for the unit ideal, whose quotient is
the zero ring. -/
@[simp]
theorem localQuotientHilbertSamuel_eq_zero_iff {I : Ideal A} {n : ℕ} :
    I.localQuotientHilbertSamuel n = 0 ↔ I = ⊤ := by
  rw [localQuotientHilbertSamuel_def, Module.length_eq_zero_iff,
    Submodule.Quotient.subsingleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, top_sup_eq]⟩
  by_contra hI
  refine (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ sup_le (le_maximalIdeal hI) ?_))
  exact pow_le_self n.succ_ne_zero

@[simp]
theorem localQuotientHilbertSamuel_top (n : ℕ) : (⊤ : Ideal A).localQuotientHilbertSamuel n = 0 :=
  localQuotientHilbertSamuel_eq_zero_iff.mpr rfl

/-- The Hilbert–Samuel function of a proper ideal takes the value `1` at `0`: the quotient by
`I + 𝔪 = 𝔪` is the residue field. -/
theorem localQuotientHilbertSamuel_zero {I : Ideal A} (hI : I ≠ ⊤) :
    I.localQuotientHilbertSamuel 0 = 1 := by
  rw [localQuotientHilbertSamuel_def, zero_add, pow_one, sup_eq_right.mpr (le_maximalIdeal hI)]
  exact length_quotient_eq_one _

/-- If the maximal ideal is finitely generated, the first-order truncation has length one plus
the dimension of the cotangent space. -/
theorem localQuotientHilbertSamuel_bot_one (hfg : (maximalIdeal A).FG) :
    (⊥ : Ideal A).localQuotientHilbertSamuel 1 =
      (Module.finrank (IsLocalRing.ResidueField A) (CotangentSpace A) : ℕ∞) + 1 := by
  let m := maximalIdeal A
  have : Module.Finite A m := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite A (CotangentSpace A) := Module.Finite.of_surjective _
    m.toCotangent_surjective
  have : Module.Finite (IsLocalRing.ResidueField A) (CotangentSpace A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have hker : Submodule.comap m.subtype (m ^ 2 : Ideal A) = m • (⊤ : Submodule A m) := by
    rw [← Submodule.comap_map_eq_of_injective m.injective_subtype (m • ⊤), Submodule.map_smul'',
      Submodule.map_subtype_top, smul_eq_mul, pow_two]
  have hlength : Module.length A (CotangentSpace A) =
      Module.length (IsLocalRing.ResidueField A) (CotangentSpace A) :=
    Module.length_eq_of_surjective (IsLocalRing.residue_surjective (R := A))
  rw [localQuotientHilbertSamuel_bot, TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (N := m) (Ideal.pow_le_self two_ne_zero), hker, length_quotient_eq_one m]
  exact congrArg (· + 1) (hlength.trans (Module.length_eq_finrank _ _))

/-- The Hilbert–Samuel function is monotone. -/
theorem localQuotientHilbertSamuel_monotone (I : Ideal A) : Monotone I.localQuotientHilbertSamuel :=
  fun _ _ h ↦ TauCeti.length_quotient_anti
    (sup_le_sup_left (pow_le_pow_right (Nat.succ_le_succ h)) I)

/-- Enlarging the ideal can only decrease its Hilbert–Samuel function. -/
theorem localQuotientHilbertSamuel_anti {I J : Ideal A} (h : I ≤ J) (n : ℕ) :
    J.localQuotientHilbertSamuel n ≤ I.localQuotientHilbertSamuel n :=
  TauCeti.length_quotient_anti (sup_le_sup_right h _)

/-- The value at `n` only depends on `I + 𝔪 ^ (n + 1)`: adding a power `𝔪 ^ k` with `n < k`
does not change it. -/
theorem localQuotientHilbertSamuel_sup_maximalIdeal_pow (I : Ideal A) {k n : ℕ} (h : n < k) :
    (I ⊔ maximalIdeal A ^ k).localQuotientHilbertSamuel n = I.localQuotientHilbertSamuel n := by
  rw [localQuotientHilbertSamuel_def, localQuotientHilbertSamuel_def, sup_assoc,
    sup_eq_right.mpr (pow_le_pow_right h : maximalIdeal A ^ k ≤ maximalIdeal A ^ (n + 1))]

/-- Over a noetherian local ring every value of the Hilbert–Samuel function is finite. -/
theorem localQuotientHilbertSamuel_ne_top [IsNoetherianRing A] (I : Ideal A) (n : ℕ) :
    I.localQuotientHilbertSamuel n ≠ ⊤ :=
  ne_top_of_le_ne_top
    (Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow (n + 1)))
    (TauCeti.length_quotient_anti le_sup_right)

/-- For a proper ideal `I`, the Hilbert–Samuel function of `I` is that of the local ring
`A ⧸ I`, measured by lengths over `A ⧸ I`. -/
@[simp]
theorem localQuotientHilbertSamuel_bot_quotient (I : Ideal A) [IsLocalRing (A ⧸ I)] (n : ℕ) :
    (⊥ : Ideal (A ⧸ I)).localQuotientHilbertSamuel n = I.localQuotientHilbertSamuel n := by
  have h : Module.length (A ⧸ I) ((A ⧸ I) ⧸ (maximalIdeal A ^ (n + 1)).map (Quotient.mk I)) =
      Module.length A (A ⧸ (maximalIdeal A ^ (n + 1) ⊔ RingHom.ker (Quotient.mk I))) :=
    length_quotient_map_of_surjective (ψ := Quotient.mk I) _ Quotient.mk_surjective
  rw [localQuotientHilbertSamuel_bot,
    ← map_maximalIdeal_of_surjective (Quotient.mk I) Quotient.mk_surjective, ← Ideal.map_pow, h,
    mk_ker, sup_comm, localQuotientHilbertSamuel_def]

/-- **Invariance under maps inducing isomorphisms of jets.** Let `f : A → B` be a ring
homomorphism into a local ring such that the composite `A → B ⧸ 𝔪_B ^ (n + 1)` is surjective with
kernel `𝔪_A ^ (n + 1)`, that is, `f` induces an isomorphism `A ⧸ 𝔪_A ^ (n + 1) ≃ B ⧸ 𝔪_B ^ (n + 1)`.
Then the Hilbert–Samuel function of the extended ideal `I B` takes the same value at `n` as that
of `I`. -/
theorem localQuotientHilbertSamuel_map_of_surjective {B : Type*} [CommRing B] [IsLocalRing B]
    (f : A →+* B) {n : ℕ}
    (hf : Function.Surjective ((Quotient.mk (maximalIdeal B ^ (n + 1))).comp f))
    (hker : (maximalIdeal B ^ (n + 1)).comap f = maximalIdeal A ^ (n + 1)) (I : Ideal A) :
    (I.map f).localQuotientHilbertSamuel n = I.localQuotientHilbertSamuel n := by
  have hker' : RingHom.ker ((Quotient.mk (maximalIdeal B ^ (n + 1))).comp f) =
      maximalIdeal A ^ (n + 1) := by
    rw [← hker, ← RingHom.comap_ker, mk_ker]
  -- Both sides are lengths of quotients of `B ⧸ 𝔪_B ^ (n + 1)`, which `A` surjects onto.
  set Q := B ⧸ maximalIdeal B ^ (n + 1)
  set q : B →+* Q := Quotient.mk (maximalIdeal B ^ (n + 1))
  have hB : Module.length Q (Q ⧸ (I.map f).map q) =
      Module.length B (B ⧸ (I.map f ⊔ RingHom.ker q)) :=
    length_quotient_map_of_surjective (ψ := q) _ Quotient.mk_surjective
  have hA : Module.length Q (Q ⧸ I.map (q.comp f)) =
      Module.length A (A ⧸ (I ⊔ RingHom.ker (q.comp f))) :=
    length_quotient_map_of_surjective (ψ := q.comp f) _ hf
  rw [localQuotientHilbertSamuel_def, localQuotientHilbertSamuel_def, ← mk_ker (I := _ ^ (n + 1)),
    ← hB, map_map, hA, hker']

/-- **Completion preserves the Hilbert–Samuel function.** For an ideal `I` of a noetherian local
ring `A` with `𝔪`-adic completion `Â`, the Hilbert–Samuel function of the extended ideal `I Â`
agrees with that of `I`: both measure `A ⧸ (I + 𝔪 ^ (n + 1)) ≃ Â ⧸ (I Â + 𝔪_Â ^ (n + 1))`. -/
@[simp]
theorem localQuotientHilbertSamuel_map_algebraMap_adicCompletion [IsNoetherianRing A]
    (I : Ideal A) (n : ℕ) :
    (I.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).localQuotientHilbertSamuel n =
      I.localQuotientHilbertSamuel n := by
  have fg := (maximalIdeal A).fg_of_isNoetherianRing
  refine localQuotientHilbertSamuel_map_of_surjective _ (fun x ↦ ?_) ?_ I
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg (n + 1) x
    rw [Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map] at hy
    exact ⟨y, (Quotient.eq.mpr hy).symm⟩
  · ext a
    rw [mem_comap, AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
      AdicCompletion.algebraMap_mem_map_pow_iff]

/-- The colength of a principal ideal contained in the maximal ideal bounds the length of
every truncation. For a principal ideal of definition this gives a finite linear bound. -/
theorem localQuotientHilbertSamuel_bot_le_mul_of_mem_maximalIdeal
    {a : A} (ha : a ∈ maximalIdeal A) (n : ℕ) :
    (⊥ : Ideal A).localQuotientHilbertSamuel n ≤
      (n + 1) * Module.length A (A ⧸ span {a}) := by
  have hJ : span {a} ≤ maximalIdeal A := (span_singleton_le_iff_mem _).mpr ha
  have h := TauCeti.length_quotient_range_pow_le (LinearMap.mul A A a) (n + 1)
  rw [← Algebra.coe_lmul_eq_mul, ← map_pow, Algebra.coe_lmul_eq_mul, range_mul', range_mul',
    ← span_singleton_pow] at h
  rw [localQuotientHilbertSamuel_bot]
  exact (TauCeti.length_quotient_anti (pow_le_pow_left hJ (n + 1))).trans h

end Ideal

namespace TauCeti

open Ideal IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- In a Noetherian local ring of Krull dimension at most one, the Hilbert–Samuel function grows
at most linearly: `ℓ(A ⧸ 𝔪 ^ (n + 1)) ≤ (n + 1) * c` for some `c : ℕ` and every `n`. -/
theorem exists_localQuotientHilbertSamuel_bot_le_mul_of_ringKrullDim_le_one [IsNoetherianRing A]
    (hd : ringKrullDim A ≤ 1) :
    ∃ c : ℕ, ∀ n, (⊥ : Ideal A).localQuotientHilbertSamuel n ≤ (n + 1) * c := by
  obtain ⟨a, ha⟩ := exists_radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hd
  have ham : a ∈ maximalIdeal A := ha ▸ (span {a}).le_radical (mem_span_singleton_self a)
  have hfin : Module.length A (A ⧸ span {a}) ≠ ⊤ := Module.length_ne_top_iff.mpr
    ((span {a}).isFiniteLength_quotient_of_isMaximal_radical (ha ▸ maximalIdeal.isMaximal A))
  refine ⟨(Module.length A (A ⧸ span {a})).toNat, fun n ↦ ?_⟩
  rw [ENat.natCast_toNat hfin]
  exact localQuotientHilbertSamuel_bot_le_mul_of_mem_maximalIdeal ham n

/-- A Noetherian local ring `(A, 𝔪)` with `ℓ(A ⧸ 𝔪 ^ (n + 1)) = (n + 2).choose 2` for every `n`,
the Hilbert–Samuel function of a regular surface point, is a regular local ring of Krull
dimension two. -/
theorem isRegularLocalRing_and_ringKrullDim_eq_two_of_localQuotientHilbertSamuel
    [IsNoetherianRing A]
    (h : ∀ n, (⊥ : Ideal A).localQuotientHilbertSamuel n = ((n + 2).choose 2 : ℕ)) :
    IsRegularLocalRing A ∧ ringKrullDim A = 2 := by
  -- The first-order truncation gives embedding dimension two.
  have hcot := h 1
  rw [localQuotientHilbertSamuel_bot_one (maximalIdeal A).fg_of_isNoetherianRing,
    ← Nat.cast_one, ← Nat.cast_add] at hcot
  have hemb : Module.finrank (IsLocalRing.ResidueField A) (CotangentSpace A) = 2 := by
    have he := ENat.natCast_inj.mp hcot
    have hthree : (1 + 2 : ℕ).choose 2 = 3 := by decide
    omega
  have hhi : ringKrullDim A ≤ 2 := by
    simpa [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hemb] using
      ringKrullDim_le_spanFinrank_maximalIdeal A
  -- In dimension at most one the growth is at most linear, contradicting quadratic growth.
  have hlo : ¬ ringKrullDim A ≤ 1 := by
    intro hd
    obtain ⟨c, hc⟩ := exists_localQuotientHilbertSamuel_bot_le_mul_of_ringKrullDim_le_one hd
    have hb := hc (2 * c)
    rw [h, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul] at hb
    have hn := ENat.natCast_le_natCast.mp hb
    have hchoose : (2 * c + 2).choose 2 = (c + 1) * (2 * c + 1) := by
      have hsub : 2 * c + 2 - 1 = 2 * c + 1 := by omega
      rw [Nat.choose_two_right, hsub]
      exact Nat.div_eq_of_eq_mul_left two_pos (by ring)
    rw [hchoose, mul_comm (c + 1)] at hn
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self c) (by omega))) hn
  obtain ⟨xs, hxs⟩ := exists_isSystemOfParameters A
  have hd : ringKrullDim A = 2 := by
    rw [← hxs.length_eq] at hhi hlo ⊢
    have h₁ : xs.length ≤ 2 := by exact_mod_cast hhi
    have h₂ : ¬ xs.length ≤ 1 := fun hd' ↦ hlo (by exact_mod_cast hd')
    have h₃ : xs.length = 2 := by omega
    exact_mod_cast h₃
  exact ⟨(IsRegularLocalRing.iff_finrank_cotangentSpace A).mpr (by simp [hemb, hd]), hd⟩

end TauCeti
