/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nakayama

/-!
# Lifting generators of primes from a quotient by a radical element

Let `x` be an element of the Jacobson radical of `R` and `𝔮` a finitely generated prime not
containing `x`. Since `𝔮` is prime and `x ∉ 𝔮`, the kernel `𝔮 ∩ (x)` of `𝔮 → R ⧸ (x)` is `x 𝔮`.
If an ideal `I ⊆ 𝔮` has the same image as `𝔮` in `R ⧸ (x)`, then `𝔮 = I + x 𝔮` and Nakayama's lemma
gives `𝔮 = I`. In particular `𝔮` is principal if its image is.

## Main results

* `Ideal.IsPrime.eq_of_le_sup_span_singleton`: a finitely generated prime `𝔮` not containing an
  element `x` of the Jacobson radical is equal to every ideal `I ⊆ 𝔮` with `𝔮 ⊆ I + (x)`.
* `Ideal.IsPrime.isPrincipal_of_isPrincipal_map_quotient_span_singleton`: a finitely generated
  prime `𝔮` not containing an element `x` of the Jacobson radical is principal as soon as its image
  in `R ⧸ (x)` is.
* `Ideal.IsPrime.eq_bot_of_le_span_singleton`: a finitely generated prime `𝔮` not containing an
  element `x` of the Jacobson radical is zero as soon as it lies in `(x)`.
-/

public section

open Ideal

variable {R : Type*} [CommRing R]

/-- **An ideal contained in a prime equals it if they agree modulo a radical element.** Let `x` be
an element of the Jacobson radical of `R` and `𝔮` a finitely generated prime ideal not containing
`x`. If an ideal `I ⊆ 𝔮` satisfies `𝔮 ⊆ I + (x)`, then `I = 𝔮`. -/
theorem Ideal.IsPrime.eq_of_le_sup_span_singleton {q : Ideal R} (hq : q.IsPrime) (hfg : q.FG)
    {x : R} (hx : x ∈ Ring.jacobson R) (hxq : x ∉ q) {I : Ideal R} (hI : I ≤ q)
    (hle : q ≤ I ⊔ span {x}) : I = q := by
  refine le_antisymm hI (Submodule.le_of_le_smul_of_le_jacobson hfg
    ((span_singleton_le_iff_mem _).mpr hx) fun a ha ↦ ?_)
  -- Write `a = i + b x` with `i ∈ I`. Then `b x ∈ q`, so `b ∈ q`.
  obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp (hle ha)
  obtain ⟨b, rfl⟩ := mem_span_singleton'.mp hy
  have hb : b ∈ q := (hq.mem_or_mem ((q.add_mem_iff_right (hI hi)).mp ha)).resolve_right hxq
  rw [mul_comm]
  exact Submodule.add_mem_sup hi (Submodule.smul_mem_smul (mem_span_singleton_self x) hb)

/-- **A prime is principal if its image modulo a radical element is.** Let `x` be an element of
the Jacobson radical of `R` and `𝔮` a finitely generated prime ideal not containing `x`. If the
image of `𝔮` in `R ⧸ (x)` is principal, then `𝔮` is principal. -/
theorem Ideal.IsPrime.isPrincipal_of_isPrincipal_map_quotient_span_singleton {q : Ideal R}
    (hq : q.IsPrime) (hfg : q.FG) {x : R} (hx : x ∈ Ring.jacobson R) (hxq : x ∉ q)
    (h : (q.map (Ideal.Quotient.mk (span {x}))).IsPrincipal) : q.IsPrincipal := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hfq, rfl⟩ := (mem_map_iff_of_surjective _ Quotient.mk_surjective).mp
    (hg ▸ Submodule.mem_span_singleton_self _ : _ ∈ q.map (Quotient.mk (span {x})))
  refine ⟨f, (hq.eq_of_le_sup_span_singleton hfg hx hxq
    ((span_singleton_le_iff_mem _).mpr hfq) ?_).symm⟩
  rw [sup_comm, ← comap_map_quotientMk, map_span, Set.image_singleton, ← map_le_iff_le_comap]
  exact hg.le

/-- Let `x` be an element of the Jacobson radical of `R` and `𝔮 ⊆ (x)` a finitely generated prime
ideal not containing `x`. Then `𝔮 = 0`. -/
theorem Ideal.IsPrime.eq_bot_of_le_span_singleton {q : Ideal R} (hq : q.IsPrime) (hfg : q.FG)
    {x : R} (hx : x ∈ Ring.jacobson R) (hxq : x ∉ q) (hle : q ≤ span {x}) : q = ⊥ :=
  (hq.eq_of_le_sup_span_singleton hfg hx hxq bot_le (hle.trans le_sup_right)).symm
