/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Coordinates

/-!
# A basis of the principal divided power envelope modulo p

For a weakly regular pair `(p, ξ)` in `A`, the principal envelope modulo `p`
is free over `A/(p,ξ^p)`, on the divided powers indexed by multiples of `p`.
We allow any model of the two quotient rings. In particular one can complete
the divided power envelope before reducing.
-/

public noncomputable section

open RingTheory.Sequence

namespace TauCeti.periodPDEnvelope

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}
  {E T : Type*} [CommRing E] [CommRing T] [Algebra A E] [Algebra E T]

local notation "D" => periodPDEnvelope p A ξ

variable (h : IsWeaklyRegular A [(p : A), ξ]) (he : (p : E) = 0)
  (hx : algebraMap A E ξ ^ p = 0) (hs : Function.Surjective (algebraMap A E))
  (g : periodPDEnvelope p A ξ →+* T) (hg : Function.Surjective g)
  (hk : ∀ x, g x = 0 → (p : periodPDEnvelope p A ξ) ∣ x)
  (hc : ∀ a : A, g (algebraMap A (periodPDEnvelope p A ξ) a) = algebraMap E T (algebraMap A E a))

local notation "b" => fun k : ℕ ↦ g (dp p A ξ (k * p))

include h he hx hs hk hc in
/-- The images of the indicated divided powers are independent, as witnessed
by the coordinate functionals. -/
theorem linearIndependent_dp_mul_mod : LinearIndependent E (b) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  choose a ha using fun j ↦ hs (c j)
  have hz : g (∑ j ∈ s, a j • dp p A ξ (j * p)) = 0 := by
    rw [map_sum]
    simpa only [Algebra.smul_def, map_mul, hc, ha] using hsum
  obtain ⟨x, hxa⟩ := hk _ hz
  let f := linearLiftMod h he hx (fun j ↦ if j = i then 1 else 0)
  have hfx : f ((p : D) * x) = 0 := by
    rw [← map_natCast (algebraMap A D), ← Algebra.smul_def, map_smul, Algebra.smul_def,
      map_natCast, he, zero_mul]
  rw [← hxa, map_sum] at hfx
  simp only [map_smul, f, linearLiftMod_dp_mul] at hfx
  simpa only [Algebra.smul_def, ha, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', ite_eq_left hi] using hfx

include hg hc in
/-- Spanning descends along every surjection of target rings. -/
theorem span_dp_mul_mod : Submodule.span E (Set.range (b)) = ⊤ := by
  refine top_unique fun x hx ↦ ?_
  clear hx
  obtain ⟨y, rfl⟩ := hg x
  have hy : y ∈ Submodule.span A (Set.range fun k : ℕ ↦ dp p A ξ (k * p)) :=
    (span_range_dp_mul p A ξ).symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨k, rfl⟩ := hmem
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ h =>
    rw [Algebra.smul_def, map_mul, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ h

/-- The basis over the truncated thickening. -/
def modBasis : Module.Basis ℕ E T :=
  Module.Basis.mk (linearIndependent_dp_mul_mod h he hx hs g hk hc) (span_dp_mul_mod g hg hc).ge

@[simp]
theorem modBasis_apply (k : ℕ) :
    modBasis h he hx hs g hg hk hc k = g (dp p A ξ (k * p)) := by
  rw [modBasis, Module.Basis.mk_apply]

end TauCeti.periodPDEnvelope
