/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.GroupTheory.Coset.Basic

/-!
# The transfer of an operator along a contraction

Let `ρ` be a representation of a group `U` on an `R`-module `V`, let `c : U →* U` be an
endomorphism whose image `c(U)` has finite index, and let `A : V →ₗ[R] V` satisfy

`A ∘ ρ(u) = ρ(c u) ∘ A` for all `u ∈ U`.

For a `U`-invariant vector `v`, the vector `A v` is fixed by `c(U)`, so `ρ(r) (A v)` depends only
on the left coset `r c(U)`. The **transfer** of `A` along `c` is the endomorphism

`T_c(A) v = ∑_{r ∈ U ⧸ c(U)} ρ(r) (A v)`

of the invariants `V^U` (`Representation.contractionTransfer`). It is the relative norm
`Representation.relNorm ρ c.range` applied to `A v`, and it does not depend on the chosen coset
representatives. The operator `A` need not be invertible, and no index is inverted, so the
transfer is defined integrally.

This is the action of the positive monoid on the invariants of a compact unipotent group in the
theory of ordinary parts: for a smooth representation `π` of a monoid containing a group `U₀`,
and an element `g` of the monoid with `g U₀ g⁻¹ ⊆ U₀` of finite index, take `c(u) = g u g⁻¹` and
`A = π(g)`; then `T_c(A) v = ∑_{n ∈ U₀ ⧸ g U₀ g⁻¹} π(n g) v`. The raw operator `π(g)` does
not preserve the `U₀`-invariants, since `π(g) v` is only fixed by `g U₀ g⁻¹`; the sum over
`U₀ ⧸ g U₀ g⁻¹` returns to them. Conjugation by `g` is injective, so `g ↦ T_g` is multiplicative
by `Representation.contractionTransfer_comp_contractionTransfer`. The transfer can differ from the
raw operator even when the latter preserves the invariants: for `U₀ = ℤ_p`, `c(z) = p z` and
trivial coefficients `𝔽_p`, the transfer of the identity is `p • id = 0`.

## Main definitions

* `Representation.contractionTransfer ρ c A hA`: the transfer `T_c(A) : V^U →ₗ[R] V^U`.

## Main results

* `Representation.coe_contractionTransfer_apply`: `T_c(A) v = relNorm ρ c.range (A v)`.
* `Representation.coe_contractionTransfer_apply_eq_sum_of_bijective`: the transfer is the sum
  over any transversal of `c(U)`.
* `Representation.coe_contractionTransfer_apply_of_surjective`: for surjective `c` the transfer
  is `A` itself, and `Representation.contractionTransfer_id`: the transfer of the identity along
  the identity is the identity.
* `Representation.coe_contractionTransfer_apply_of_forall_apply_eq`: if `A v` is fixed by all of
  `U`, its transfer is `[U : c(U)] • A v`.
* `Representation.contractionTransfer_comp_contractionTransfer`: for injective `c`,
  `T_c(A) ∘ T_d(B) = T_{c ∘ d}(A ∘ B)`.
* `Representation.IntertwiningMap.invariantsMap_contractionTransfer`: an intertwining map `F`
  with `F ∘ A = B ∘ F` intertwines the transfers of `A` and `B`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.2.2, equation (2.2.1).
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), §3.1 (the Hecke action of the positive
  monoid on `N₀`-invariants).
-/

public section

namespace Representation

variable {R U V W : Type*} [CommRing R] [Group U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (ρ : Representation R U V) {σ : Representation R U W}
  {c : U →* U} {A : V →ₗ[R] V}

/-- If `A ∘ ρ(u) = ρ(c u) ∘ A`, then `A` sends a `U`-invariant vector to a vector fixed by
`c(U)`. -/
private theorem apply_apply_eq_of_mem_invariants (hA : ∀ u x, A (ρ u x) = ρ (c u) (A x))
    {v : V} (hv : v ∈ ρ.invariants) (h : c.range) : ρ h (A v) = A v := by
  obtain ⟨_, u, rfl⟩ := h
  rw [← hA, (mem_invariants ρ v).1 hv u]

variable [Fintype (U ⧸ c.range)]

variable (c A) in
/-- The **transfer** of `A` along a contraction `c : U →* U` whose image has finite index:
the endomorphism `v ↦ ∑_{r ∈ U ⧸ c(U)} ρ(r) (A v)` of the `U`-invariants, for `A` satisfying
`A ∘ ρ(u) = ρ(c u) ∘ A`. The sum does not depend on the coset representatives
(`Representation.coe_contractionTransfer_apply_eq_sum_of_bijective`). -/
noncomputable def contractionTransfer (hA : ∀ u x, A (ρ u x) = ρ (c u) (A x)) :
    ρ.invariants →ₗ[R] ρ.invariants :=
  (relNorm ρ c.range ∘ₗ A).restrict fun _ hv ↦ (mem_invariants ρ _).2
    (relNorm_apply_eq_self ρ (apply_apply_eq_of_mem_invariants ρ hA hv))

variable (hA : ∀ u x, A (ρ u x) = ρ (c u) (A x))

/-- The transfer of `A` along `c` is the relative norm of `c(U)` applied to `A v`. -/
@[simp]
theorem coe_contractionTransfer_apply (v : ρ.invariants) :
    (contractionTransfer ρ c A hA v : V) = relNorm ρ c.range (A v) :=
  (rfl)

/-- **The transfer does not depend on the coset representatives.** For any family `f` whose
classes exhaust `U ⧸ c(U)` bijectively, `T_c(A) v = ∑ i, ρ(f i) (A v)`. -/
theorem coe_contractionTransfer_apply_eq_sum_of_bijective {ι : Type*} [Fintype ι] (f : ι → U)
    (hf : Function.Bijective fun i ↦ ((f i : U) : U ⧸ c.range)) (v : ρ.invariants) :
    (contractionTransfer ρ c A hA v : V) = ∑ i, ρ (f i) (A v) := by
  rw [coe_contractionTransfer_apply,
    relNorm_apply_eq_sum_of_bijective ρ f hf (apply_apply_eq_of_mem_invariants ρ hA v.property)]

/-- When `c` is surjective, the quotient `U ⧸ c(U)` has a single element and the transfer of `A`
is `A` itself. -/
theorem coe_contractionTransfer_apply_of_surjective (hc : Function.Surjective c)
    (v : ρ.invariants) : (contractionTransfer ρ c A hA v : V) = A v := by
  have hf : Function.Bijective fun _ : Unit ↦ ((1 : U) : U ⧸ c.range) :=
    ⟨fun _ _ _ ↦ rfl, fun q ↦ ⟨(), by
      induction q using QuotientGroup.induction_on with
      | H x => exact QuotientGroup.eq.2 (hc _)⟩⟩
  simp [coe_contractionTransfer_apply_eq_sum_of_bijective ρ hA _ hf]

/-- If `A v` is fixed by all of `U`, its transfer is `[U : c(U)] • A v`. -/
theorem coe_contractionTransfer_apply_of_forall_apply_eq {v : ρ.invariants}
    (hv : ∀ u, ρ u (A v) = A v) :
    (contractionTransfer ρ c A hA v : V) = c.range.index • A v := by
  rw [coe_contractionTransfer_apply, relNorm_apply_of_forall_apply_eq ρ hv]

omit [Fintype (U ⧸ c.range)] in
/-- The transfer of the identity along the identity is the identity. -/
@[simp]
theorem contractionTransfer_id [Fintype (U ⧸ (MonoidHom.id U).range)] :
    contractionTransfer ρ (MonoidHom.id U) LinearMap.id (fun _ _ ↦ rfl) = LinearMap.id :=
  LinearMap.ext fun v ↦ Subtype.ext <|
    coe_contractionTransfer_apply_of_surjective ρ _ Function.surjective_id v

/-- **The transfer is multiplicative.** For contractions `c` and `d` with `c` injective, and
operators with `A ∘ ρ(u) = ρ(c u) ∘ A` and `B ∘ ρ(u) = ρ(d u) ∘ B`,
`T_c(A) ∘ T_d(B) = T_{c ∘ d}(A ∘ B)`: the products `r * c(s)` of representatives `r` of
`U ⧸ c(U)` and `s` of `U ⧸ d(U)` represent the cosets of `c(d(U))`. -/
theorem contractionTransfer_comp_contractionTransfer {d : U →* U} [Fintype (U ⧸ d.range)]
    [Fintype (U ⧸ (c.comp d).range)] (hc : Function.Injective c) {B : V →ₗ[R] V}
    (hB : ∀ u x, B (ρ u x) = ρ (d u) (B x)) :
    contractionTransfer ρ c A hA ∘ₗ contractionTransfer ρ d B hB =
      contractionTransfer ρ (c.comp d) (A ∘ₗ B) (fun u x ↦ by simp [hA, hB]) := by
  ext v
  have hf := Subgroup.mk_out_mul_map_out_bijective hc d.range
  rw [← MonoidHom.range_comp] at hf
  rw [LinearMap.comp_apply, coe_contractionTransfer_apply, coe_contractionTransfer_apply,
    coe_contractionTransfer_apply_eq_sum_of_bijective ρ _ _ hf, Fintype.sum_prod_type,
    relNorm_apply, relNorm_apply]
  simp [map_sum, hA]

/-- **Intertwining maps commute with the transfer.** If `F : ρ → σ` intertwines the
representations and `F ∘ A = B ∘ F`, then on invariants `F ∘ T_c(A) = T_c(B) ∘ F`. -/
theorem IntertwiningMap.invariantsMap_contractionTransfer (F : ρ.IntertwiningMap σ)
    {B : W →ₗ[R] W} (hB : ∀ u y, B (σ u y) = σ (c u) (B y)) (hF : ∀ x, F (A x) = B (F x))
    (v : ρ.invariants) :
    F.invariantsMap (contractionTransfer ρ c A hA v) =
      contractionTransfer σ c B hB (F.invariantsMap v) := by
  ext
  simp [hF]

end Representation
