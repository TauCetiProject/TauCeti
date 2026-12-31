/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# The dual of a Kashiwara crystal

For a crystal `B` over a Cartan datum `D` (`TauCeti.KashiwaraCrystal`), the *dual* (or reversed)
crystal `B^∨ = {b^∨ : b ∈ B}` has

* `wt (b^∨) = −wt b`,
* `εᵢ (b^∨) = φᵢ b` and `φᵢ (b^∨) = εᵢ b`,
* `eᵢ (b^∨) = (fᵢ b)^∨` and `fᵢ (b^∨) = (eᵢ b)^∨`.

Here `B^∨` is the crystal `TauCeti.KashiwaraCrystal.dual` on the same type `B`, so `b^∨` is `b`
itself. Duality reverses tensor products: `(b₁ ⊗ b₂)^∨ ↦ b₂^∨ ⊗ b₁^∨` is a strict isomorphism
`(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨`. It exchanges the two halves of Kashiwara's tie convention: on a tie
`φᵢ b₁ = εᵢ b₂` the lowering operator of `B₁ ⊗ B₂` acts on `b₂`, and dually the raising operator
of `B₂^∨ ⊗ B₁^∨` acts on its left factor `b₂^∨`.

Duality is an involution, commutes with transport along bijections, and is functorial: a
morphism, strict morphism, embedding or strict isomorphism `B₁ → B₂` is one `B₁^∨ → B₂^∨`
through the same map. It preserves seminormality, sends `T_λ` to `T_(−λ)` and fixes the
elementary crystal `Bᵢ` up to the strict isomorphism `bᵢ(n)^∨ ↦ bᵢ(−n)`.

When `B` is the crystal of a based module `M`, the crystal of `M` with its action twisted by an
automorphism exchanging the raising and lowering generators is `B^∨`; this is how the
lowest-weight modules obtained from `V(λ)` are handled, and tensor products of such crystals with
ordinary ones are read through `TauCeti.KashiwaraCrystal.StrictIso.dualTensor`.

## Main definitions

* `TauCeti.KashiwaraCrystal.dual`: the dual crystal `B^∨`.
* `TauCeti.KashiwaraCrystal.StrictIso.dualTensor`: the strict isomorphism
  `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨`, `(b₁ ⊗ b₂)^∨ ↦ b₂^∨ ⊗ b₁^∨`.
* `TauCeti.KashiwaraCrystal.Hom.dual`, `TauCeti.KashiwaraCrystal.StrictIso.dual`: the duals of
  morphisms and strict isomorphisms.
* `TauCeti.KashiwaraCrystal.StrictIso.dualElementary`: `Bᵢ^∨ ≅ Bᵢ`.

## Main results

* `TauCeti.KashiwaraCrystal.dual_dual`: duality is an involution.
* `TauCeti.KashiwaraCrystal.dual_tensor`: `(B₁ ⊗ B₂)^∨` is the transport of `B₂^∨ ⊗ B₁^∨` along
  the exchange of factors.
* `TauCeti.KashiwaraCrystal.dual_ofWeight`: `T_λ^∨ = T_(−λ)`.
* `TauCeti.KashiwaraCrystal.isSeminormal_dual_iff`: `B^∨` is seminormal exactly when `B` is.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.4.

The dual crystal and the tensor-reversing isomorphism follow the existing formalization for
normal crystals, `TauCeti.NormalCrystal.dual` and the strict morphisms
`TauCeti.NormalCrystal.dualTensor` and `TauCeti.NormalCrystal.dualTensorInv`, adapted to string
functions with values in `WithBot ℤ`.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B₁ B₂ B₃ : Type*}

/-! ### The dual crystal -/

section Dual

variable (c : KashiwaraCrystal D B)

/-- The **dual crystal** `B^∨` (Kashiwara's §7.4), on the same type: the weight is negated, and
the raising and lowering operators and the string functions `εᵢ` and `φᵢ` are exchanged. -/
def dual : KashiwaraCrystal D B where
  wt x := -c.wt x
  e := c.f
  f := c.e
  ε := c.φ
  φ := c.ε
  φ_eq_ε_add i x := by
    rw [c.φ_eq_ε_add, map_neg, LinearMap.neg_apply, add_assoc, ← WithBot.coe_add,
      add_neg_cancel, WithBot.coe_zero, add_zero]
  f_eq_some_iff := c.e_eq_some_iff
  wt_of_e_eq_some h := by rw [c.wt_of_f_eq_some h, neg_sub, sub_eq_neg_add]
  ε_of_e_eq_some h := c.φ_of_f_eq_some h
  e_eq_none_of_ε_eq_bot h := c.f_eq_none_of_φ_eq_bot h

@[simp]
theorem dual_wt (x : B) : c.dual.wt x = -c.wt x := (rfl)

@[simp]
theorem dual_e : c.dual.e = c.f := (rfl)

@[simp]
theorem dual_f : c.dual.f = c.e := (rfl)

@[simp]
theorem dual_ε : c.dual.ε = c.φ := (rfl)

@[simp]
theorem dual_φ : c.dual.φ = c.ε := (rfl)

/-- **Duality is an involution**: `(B^∨)^∨ = B`. -/
@[simp]
theorem dual_dual : c.dual.dual = c := by
  ext <;> simp

theorem dual_injective : Function.Injective (dual : KashiwaraCrystal D B → KashiwaraCrystal D B) :=
  Function.Involutive.injective dual_dual

@[simp]
theorem dual_inj {d : KashiwaraCrystal D B} : c.dual = d.dual ↔ c = d :=
  dual_injective.eq_iff

/-- Duality commutes with transport along a bijection. -/
theorem dual_transport (σ : B ≃ B₁) : (c.transport σ).dual = c.dual.transport σ := by
  ext <;> simp

end Dual

/-! ### Duality reverses tensor products -/

section Tensor

variable (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)

namespace StrictIso

/-- **Duality reverses tensor products** (Kashiwara's §7.4): the strict isomorphism
`(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨`, `(b₁ ⊗ b₂)^∨ ↦ b₂^∨ ⊗ b₁^∨`. -/
def dualTensor : StrictIso (c.tensor d).dual (d.dual.tensor c.dual) where
  toEquiv := Equiv.prodComm B₁ B₂
  wt_toFun x := by simp [neg_add_rev]
  ε_toFun i x := by simp [max_comm]
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodComm_apply, Prod.swap_prod_mk, dual_e]
    by_cases h : d.ε i x₂ < c.φ i x₁
    · rw [tensor_f_of_lt h, tensor_e_of_lt (c := d.dual) (d := c.dual) (by simpa using h)]
      simp [Option.map_map, Function.comp_def]
    · rw [tensor_f_of_le (not_lt.1 h), tensor_e_of_le (c := d.dual) (d := c.dual)
        (by simpa using not_lt.1 h)]
      simp [Option.map_map, Function.comp_def]

@[simp]
theorem dualTensor_apply (x : B₁ × B₂) : dualTensor c d x = x.swap := (rfl)

@[simp]
theorem dualTensor_symm_apply (x : B₂ × B₁) : (dualTensor c d).symm x = x.swap :=
  (dualTensor c d).injective (by simp)

@[simp]
theorem toEquiv_dualTensor : (dualTensor c d).toEquiv = Equiv.prodComm B₁ B₂ := (rfl)

end StrictIso

/-- **Duality reverses tensor products**: `(B₁ ⊗ B₂)^∨` is the transport of `B₂^∨ ⊗ B₁^∨` along
the exchange of factors `B₂ × B₁ ≃ B₁ × B₂`. -/
theorem dual_tensor :
    (c.tensor d).dual = (d.dual.tensor c.dual).transport (Equiv.prodComm B₂ B₁) :=
  (StrictIso.dualTensor c d).symm.eq_transport.trans (congrArg _ (Equiv.ext fun x => by simp))

end Tensor

/-! ### The crystals `T_λ` and `Bᵢ` -/

section Examples

variable (D)

/-- The dual of `T_λ` is `T_(−λ)`. -/
@[simp]
theorem dual_ofWeight (μ : X) : (ofWeight D μ).dual = ofWeight D (-μ) := by
  ext <;> simp

namespace StrictIso

variable [DecidableEq ι] (i : ι)

/-- The elementary crystal `Bᵢ` is self-dual: `bᵢ(n)^∨ ↦ bᵢ(−n)` is a strict isomorphism
`Bᵢ^∨ ≅ Bᵢ`. -/
def dualElementary : StrictIso (elementary D i).dual (elementary D i) where
  toEquiv := Equiv.neg ℤ
  wt_toFun n := by simp [neg_smul]
  ε_toFun j n := by
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  e_toFun j n := by
    by_cases hj : j = i
    · subst hj
      simp only [Equiv.toFun_as_coe, Equiv.neg_apply, elementary_e_self, dual_e,
        elementary_f_self, Option.map_some, Option.some.injEq]
      omega
    · simp [hj]

@[simp]
theorem dualElementary_apply (n : ℤ) : dualElementary D i n = -n := (rfl)

@[simp]
theorem dualElementary_symm_apply (n : ℤ) : (dualElementary D i).symm n = -n :=
  (dualElementary D i).injective (by simp)

end StrictIso

end Examples

/-! ### Duals of morphisms -/

namespace Hom

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}

/-- A morphism `B₁ → B₂` is also a morphism `B₁^∨ → B₂^∨`, through the same map. -/
def dual (ψ : Hom c₁ c₂) : Hom c₁.dual c₂.dual where
  toFun := ψ
  wt_of_toFun_eq_some h := by simp [ψ.wt_of_apply_eq_some h]
  ε_of_toFun_eq_some h := ψ.φ_of_apply_eq_some h
  f_of_toFun_eq_some he h h' := ψ.e_of_apply_eq_some he h h'

@[simp]
theorem dual_apply (ψ : Hom c₁ c₂) (x : B₁) : ψ.dual x = ψ x := (rfl)

@[simp]
theorem coe_dual (ψ : Hom c₁ c₂) : ⇑ψ.dual = ψ := (rfl)

@[simp]
theorem dual_id : (Hom.id c₁).dual = Hom.id c₁.dual :=
  ext fun x => by simp

@[simp]
theorem dual_comp (χ : Hom c₂ c₃) (ψ : Hom c₁ c₂) : (χ.comp ψ).dual = χ.dual.comp ψ.dual :=
  ext fun x => by simp

/-- A morphism is strict on the dual crystals exactly when it is strict. -/
@[simp]
theorem isStrict_dual_iff {ψ : Hom c₁ c₂} : ψ.dual.IsStrict ↔ ψ.IsStrict :=
  ⟨fun h => ⟨h.map_f, h.map_e⟩, fun h => ⟨h.map_f, h.map_e⟩⟩

/-- A morphism is an embedding of the dual crystals exactly when it is an embedding. -/
@[simp]
theorem isEmbedding_dual_iff {ψ : Hom c₁ c₂} : ψ.dual.IsEmbedding ↔ ψ.IsEmbedding := by
  rw [isEmbedding_def, isEmbedding_def, coe_dual]

end Hom

namespace StrictIso

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}

/-- A strict isomorphism `B₁ ≅ B₂` is also a strict isomorphism `B₁^∨ ≅ B₂^∨`, through the same
bijection. -/
def dual (ψ : StrictIso c₁ c₂) : StrictIso c₁.dual c₂.dual where
  toEquiv := ψ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp

@[simp]
theorem dual_apply (ψ : StrictIso c₁ c₂) (x : B₁) : ψ.dual x = ψ x := (rfl)

@[simp]
theorem dual_symm_apply (ψ : StrictIso c₁ c₂) (y : B₂) : ψ.dual.symm y = ψ.symm y :=
  ψ.dual.injective (by simp)

variable (c₁) in
@[simp]
theorem dual_refl : (StrictIso.refl c₁).dual = StrictIso.refl c₁.dual :=
  ext fun x => by simp

@[simp]
theorem dual_symm (ψ : StrictIso c₁ c₂) : ψ.symm.dual = ψ.dual.symm :=
  ext fun y => ψ.dual.injective (by simp)

@[simp]
theorem dual_trans (ψ : StrictIso c₁ c₂) (χ : StrictIso c₂ c₃) :
    (ψ.trans χ).dual = ψ.dual.trans χ.dual :=
  ext fun x => by simp

@[simp]
theorem toHom_dual (ψ : StrictIso c₁ c₂) : ψ.dual.toHom = ψ.toHom.dual :=
  Hom.ext fun x => by simp

end StrictIso

/-! ### Powers of the raising operators -/

/-- If `eᵢᵃ u = v`, `0 ≤ φᵢ u`, and `εᵢ v = 0` or `φᵢ v = 0`, then `a = 0` or `εᵢ u = a`. -/
theorem eq_zero_or_ε_eq_of_iterate_e_eq_some (c : KashiwaraCrystal D B) {i : ι} {u v : B} {a : ℕ}
    (hu : 0 ≤ c.φ i u) (hv : c.ε i v = 0 ∨ c.φ i v = 0)
    (h : Option.iterate (c.e i) a u = some v) : a = 0 ∨ c.ε i u = a := by
  simpa using c.dual.eq_zero_or_φ_eq_of_iterate_f_eq_some (i := i) (u := u) (v := v)
    (by simpa using hu) (by simpa using hv.symm) (by simpa using h)

/-! ### Seminormality -/

/-- **The dual of a seminormal crystal is seminormal**: its `eᵢ`- and `fᵢ`-strings are the
`fᵢ`- and `eᵢ`-strings of the original crystal. -/
theorem IsSeminormal.dual {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    c.dual.IsSeminormal :=
  ⟨hc.isSome_iterate_f_iff, hc.isSome_iterate_e_iff⟩

@[simp]
theorem isSeminormal_dual_iff {c : KashiwaraCrystal D B} : c.dual.IsSeminormal ↔ c.IsSeminormal :=
  ⟨fun h => by simpa using h.dual, IsSeminormal.dual⟩

end KashiwaraCrystal

end TauCeti
