/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.DividedPowers
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius

/-!
# The base map for crystalline comparison

Let `P = (A,(p))` be a crystalline prism and `J` a divided power ideal of `A`.
The map `ψ : A/J → A/p` induced by Frobenius is the scalar map used in the
Frobenius twist in Bhatt–Scholze, *Prisms and prismatic cohomology*, Notation 5.1.
Its kernel is the maximal divided power ideal modulo `J`.
-/

public noncomputable section

namespace TauCeti.Prism.IsCrystalline

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (h : P.IsCrystalline) {J : Ideal A} (d : DividedPowers J)

/-- The base map for the Frobenius twist on the crystalline side. -/
@[expose] def pdFrobenius : A ⧸ J →+* A ⧸ P.ideal :=
  Ideal.frobeniusQuot J P.ideal p
    (by rw [P.isCrystalline_iff.mp h]; exact Ideal.mem_span_singleton_self _)
    (fun _ hx ↦ h.mem_factorialDvdPowIdeal_iff.mp (d.le_factorialDvdPowIdeal hx))

@[simp]
theorem pdFrobenius_mk (x : A) :
    h.pdFrobenius d (Ideal.Quotient.mk J x) = Ideal.Quotient.mk P.ideal (x ^ p) :=
  Ideal.frobeniusQuot_mk _ _ x

/-- Alternatively, apply the Frobenius lift before reduction. -/
theorem pdFrobenius_mk_eq_mk_frobenius (x : A) :
    h.pdFrobenius d (Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk P.ideal (DeltaRing.frobenius p A x) := by
  rw [pdFrobenius_mk, eq_comm, Ideal.Quotient.eq, P.isCrystalline_iff.mp h,
    Ideal.mem_span_singleton]
  exact DeltaRing.natCast_dvd_frobenius_sub_pow x

/-- The kernel is exactly the quotient of the maximal divided power ideal by `J`. -/
theorem ker_pdFrobenius :
    RingHom.ker (h.pdFrobenius d) = (factorialDvdPowIdeal A).map (Ideal.Quotient.mk J) := by
  have hh : (RingHom.ker (h.pdFrobenius d)).comap (Ideal.Quotient.mk J) =
      factorialDvdPowIdeal A := by
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, pdFrobenius_mk, Ideal.Quotient.eq_zero_iff_mem,
      h.mem_factorialDvdPowIdeal_iff]
  rw [← hh, Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]

/-- The base map is injective precisely for the maximal divided power ideal. -/
theorem pdFrobenius_injective_iff :
    Function.Injective (h.pdFrobenius d) ↔ J = factorialDvdPowIdeal A := by
  rw [pdFrobenius, Ideal.frobeniusQuot_injective_iff]
  exact ⟨fun f ↦ le_antisymm d.le_factorialDvdPowIdeal
    (fun x hx ↦ f x (h.mem_factorialDvdPowIdeal_iff.mp hx)),
    fun e x hx ↦ e.symm ▸ h.mem_factorialDvdPowIdeal_iff.mpr hx⟩

/-- Naturality in maps preserving the two ideals. No compatibility with the chosen
Frobenius lifts is needed. -/
theorem pdFrobenius_naturality {B : Type*} [CommRing B] [DeltaRing p B] {Q : Prism p B}
    (hQ : Q.IsCrystalline) {K : Ideal B} (dK : DividedPowers K)
    (f : A →+* B) (hJK : J ≤ K.comap f) (hPQ : P.ideal ≤ Q.ideal.comap f) :
    (Ideal.quotientMap Q.ideal f hPQ).comp (h.pdFrobenius d) =
      (hQ.pdFrobenius dK).comp (Ideal.quotientMap K f hJK) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, RingHom.comp_apply, pdFrobenius_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, pdFrobenius_mk, map_pow]

end TauCeti.Prism.IsCrystalline
