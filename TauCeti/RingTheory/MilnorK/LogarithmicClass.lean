/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import TauCeti.RingTheory.Kaehler.DeRham.Surjective
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# The de Rham class of a differential symbol

Let `S` be an `A`-algebra in which a natural number `n` is nilpotent, for instance an algebra over
`ℤ / p ^ k` with `n = p`. The differential symbol of a class of `K_*ᴹ(S)` is a closed form. This
file proves that its class in the de Rham cohomology of `S` over `A` only depends on the reduction
modulo `n`: if two classes of `K_*ᴹ(S)` have the same image under a surjection `h : S → F` with
kernel in `(n)`, then their differential symbols differ by an exact form.

The point is that for a unit `u = 1 + n a` the form `u⁻¹ du` is exact. A primitive is a finite
polynomial `∑_{i ≥ 1} (-1) ^ (i - 1) cᵢ a ^ i` that resembles the logarithm series. Its coefficients
are chosen integers `cᵢ` with `i cᵢ = n ^ i` in `S`. They exist because `n ^ N = 0` in `S` for some
`N`, and `gcd(i, n ^ N)` divides `n ^ i`. They need not be unique, so this does not define a
quotient `n ^ i / i` in `S`.

## Main results

* `TauCeti.MilnorK.dlog_sub_dlog_mem_range_extDeriv`: the de Rham class of the differential symbol
  only depends on the reduction modulo a nilpotent integer.
* `TauCeti.MilnorK.exists_map_eq_dlog_of_pow_nsmul_eq_zero`: if `F = B / p` and `p ^ k x = 0` in
  `K_*ᴹ(F)`, then `dlog x` lifts to a form `ω` on `B` with `p ^ k ω` exact modulo `p ^ (k + 1)`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

namespace TauCeti.MilnorK

variable {A S F : Type*} [CommRing A] [CommRing S] [CommRing F]

variable [Algebra A S]

open KaehlerDeRham in
variable (A S) in
/-- The class of the differential symbol in de Rham cohomology. -/
private noncomputable def dlogClass : MilnorK S →+* (isDGAlgebra A S).Cohomology :=
  (Ideal.Quotient.mk _).comp ((dlog A (R := S) : MilnorK S →+* _).codRestrict
    (isDGAlgebra A S).cycles fun x ↦ (IsDGAlgebra.mem_cycles _).mpr (extDeriv_dlog x))

open KaehlerDeRham in
private theorem dlogClass_apply (x : MilnorK S) : dlogClass A S x =
    Ideal.Quotient.mk _ ⟨dlog A x, (IsDGAlgebra.mem_cycles _).mpr (extDeriv_dlog x)⟩ :=
  rfl

/-- **The de Rham class of a differential symbol depends only on the reduction modulo a nilpotent
integer.** Let `n` be a natural number that is nilpotent in `S`, and let `h : S → F` be a surjective
ring homomorphism with kernel in `(n)`. If `x, y ∈ K_*ᴹ(S)` have the same image in `K_*ᴹ(F)`, then
`dlog x - dlog y` is exact. -/
theorem dlog_sub_dlog_mem_range_extDeriv {n : ℕ} (hn : IsNilpotent (n : S))
    {h : S →+* F} (hh : Function.Surjective h) (hker : RingHom.ker h ≤ Ideal.span {(n : S)})
    {x y : MilnorK S} (hxy : map h x = map h y) :
    dlog A x - dlog A y ∈ LinearMap.range (KaehlerDeRham.extDeriv A S) := by
  have hloc : IsLocalHom h := h.isLocalHom_of_surjective_of_isNilpotent_ker hh fun z hz ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hker (RingHom.mem_ker.mpr hz))
    exact (Commute.all _ _).isNilpotent_mul_right hn
  have hunit : Function.Surjective (Units.map (h : S →* F)) :=
    IsLocalRing.surjective_units_map_of_local_ringHom h hh hloc
  -- Units with the same reduction have the same class.
  have hcl {u v : Sˣ} (huv : Units.map (h : S →* F) u = Units.map (h : S →* F) v) :
      dlogClass A S (ofUnit u) = dlogClass A S (ofUnit v) := by
    have hdvd : (n : S) ∣ (u * v⁻¹ : Sˣ) - 1 := by
      refine Ideal.mem_span_singleton.mp (hker ?_)
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      have : Units.map (h : S →* F) (u * v⁻¹) = 1 := by rw [map_mul, map_inv, huv, mul_inv_cancel]
      simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] using congrArg Units.val this
    obtain ⟨y, hy⟩ := (KaehlerDifferential.D A S).exists_apply_eq_logDeriv hn hdvd
    rw [← sub_eq_zero, ← map_sub, sub_eq_add_neg, ← ofUnit_inv, ← ofUnit_mul, dlogClass_apply,
      IsDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries]
    refine ⟨algebraMap S _ y, ?_⟩
    dsimp only
    rw [KaehlerDeRham.extDeriv_algebraMap, hy, Derivation.logDeriv_apply,
      LinearMap.map_smul, dlog_ofUnit]
  choose σ hσ using hunit
  let L : MilnorK F →+* (KaehlerDeRham.isDGAlgebra A S).Cohomology :=
    lift (.mk' (fun a ↦ dlogClass A S (ofUnit (σ a.toMul))) fun a b ↦ by
      rw [← map_add, ← ofUnit_mul]
      exact hcl (by rw [map_mul, hσ, hσ, hσ, toMul_add])) fun a b hab ↦ by
      -- Lift the Steinberg relation: `1 - σ a` is a unit, with reduction `b`.
      have hσa : h (σ a) = a := by
        simpa only [Units.coe_map, MonoidHom.coe_ofClass] using congrArg Units.val (hσ a)
      have hb : h (1 - σ a) = b := by rw [map_sub, map_one, hσa, ← hab, add_sub_cancel_left]
      obtain ⟨v, hv⟩ : IsUnit (1 - σ a : S) := isUnit_of_map_unit h _ (hb ▸ b.isUnit)
      have hv' : Units.map (h : S →* F) v = b := Units.ext (by
        rw [Units.coe_map, MonoidHom.coe_ofClass, hv, hb])
      have hv1 : (σ a : S) + v = 1 := by rw [hv, add_sub_cancel]
      simp only [AddMonoidHom.mk'_apply, toMul_ofMul]
      rw [hcl ((hσ b).trans hv'.symm), ← map_mul, ofUnit_mul_ofUnit_of_add_eq_one hv1, map_zero]
  have hL : L.comp (map h) = dlogClass A S := ringHom_ext fun a ↦ by
    rw [RingHom.comp_apply, map_ofUnit, lift_ofUnit]
    exact hcl (hσ _)
  have := (RingHom.congr_fun hL x).symm.trans ((congrArg L hxy).trans (RingHom.congr_fun hL y))
  rw [dlogClass_apply, dlogClass_apply] at this
  exact (IsDGAlgebra.quotientMk_eq_quotientMk_iff _).mp this

/-- **Lifting the symbol of a torsion class.** Let `f : B → F` be a surjective homomorphism of
`A`-algebras with kernel `(p)`, for a natural number `p`. If `p ^ k x = 0` in `K_*ᴹ(F)`, then
`dlog x` lifts to a form `ω` on `B` such that `p ^ k ω` is exact modulo `p ^ (k + 1)`. -/
theorem exists_map_eq_dlog_of_pow_nsmul_eq_zero {B : Type*} [CommRing B] [Algebra A B] [Algebra A F]
    {p : ℕ} {f : B →ₐ[A] F} (hf : Function.Surjective f)
    (hker : RingHom.ker (f : B →+* F) = Ideal.span {(p : B)}) {k : ℕ} {x : MilnorK F}
    (hx : p ^ k • x = 0) : ∃ ω, KaehlerDeRham.map f ω = dlog A x ∧
      ∃ a b, p ^ k • ω = KaehlerDeRham.extDeriv A B a + p ^ (k + 1) • b := by
  -- Lift `x` to `x' ∈ K_*ᴹ(S)`, where `S = B / p ^ (k + 1)`. The form `p ^ k dlog x'` is exact.
  let S := B ⧸ Ideal.span {((p ^ (k + 1) : ℕ) : B)}
  let g : B →ₐ[A] S := Ideal.Quotient.mkₐ A _
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective _ _
  have hpF : (p : F) = 0 := by
    rw [← map_natCast f]
    exact RingHom.mem_ker.mp (hker.ge (Ideal.mem_span_singleton_self _))
  have hfS (b : B) (hb : b ∈ Ideal.span {((p ^ (k + 1) : ℕ) : B)}) : f b = 0 := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [map_mul, map_natCast, Nat.cast_pow, hpF, zero_pow k.succ_ne_zero, zero_mul]
  let h : S →ₐ[A] F := Ideal.Quotient.liftₐ _ f hfS
  have hgh : h.comp g = f := Ideal.Quotient.liftₐ_comp ..
  have hh : Function.Surjective h := Ideal.Quotient.lift_surjective_of_surjective _ hfS hf
  have hkh : RingHom.ker (h : S →+* F) = Ideal.span {(p : S)} := by
    refine (Ideal.ker_quotient_lift (f : B →+* F) hfS).trans ?_
    rw [hker, Ideal.map_span, Set.image_singleton, map_natCast]
  have hpS : IsNilpotent (p : S) := ⟨k + 1, by
    rw [← map_natCast g, ← map_pow, ← Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)⟩
  have : IsLocalHom (h : S →+* F) :=
    (h : S →+* F).isLocalHom_of_surjective_of_isNilpotent_ker hh fun z hz ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hkh.le (RingHom.mem_ker.mpr hz))
      exact (Commute.all _ _).isNilpotent_mul_right hpS
  obtain ⟨x', rfl⟩ := map_surjective (f := (h : S →+* F))
    (IsLocalRing.surjective_units_map_of_local_ringHom _ hh this) x
  have hex := dlog_sub_dlog_mem_range_extDeriv (A := A) (h := (h : S →+* F)) hpS hh hkh.le
    (x := p ^ k • x') (y := 0) (by rw [map_nsmul, hx, map_zero])
  obtain ⟨ω, hω⟩ := KaehlerDeRham.map_surjective hg (dlog A x')
  refine ⟨ω, by rw [← map_dlog, ← hω, ← hgh, KaehlerDeRham.map_comp, DGAlgHom.comp_apply], ?_⟩
  rw [map_zero, sub_zero, map_nsmul, ← hω, ← map_nsmul] at hex
  simpa only [Nat.cast_smul_eq_nsmul] using
    (KaehlerDeRham.map_mem_range_extDeriv_iff_exists_eq_add_smul hg (Ideal.Quotient.mkₐ_ker A _)
      ((KaehlerDifferential.D A B).map_natCast _)).mp hex

end TauCeti.MilnorK
