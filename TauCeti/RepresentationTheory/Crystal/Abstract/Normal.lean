/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Abstract.Tensor
public import TauCeti.RepresentationTheory.Crystal.Tensor

/-!
# Comparison between abstract seminormal crystals and `NormalCrystal`

Over a root datum `P : RootDatum ι X Y` with base `b : P.Base`, the simple roots are
`fun i : b.support => P.root i` and the simple coroots are
`fun i : b.support => P.toLinearMap.flip (P.coroot i)`. This file shows that a `NormalCrystal`
over `(P, b)` is the same object as a seminormal `AbstractCrystal` over these roots and coroots:

* `TauCeti.NormalCrystal.toAbstractCrystal` embeds any `NormalCrystal P b B` as a seminormal
  `AbstractCrystal`;
* `TauCeti.AbstractCrystal.toNormalCrystal` recovers a `NormalCrystal P b B` from any seminormal
  `AbstractCrystal`;
* `TauCeti.NormalCrystal.equivSeminormalAbstractCrystal` is the resulting bijection between
  `NormalCrystal P b B` and seminormal `AbstractCrystal`s on `B`;
* the correspondence commutes with tensor products
  (`TauCeti.NormalCrystal.toAbstractCrystal_tensor`) and duality
  (`TauCeti.NormalCrystal.toAbstractCrystal_dual`), and induces equivalences between
  `NormalCrystal.StrictHom` / `NormalCrystal.StrictIso` and total strict morphisms / isomorphisms
  of abstract crystals.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2–7.4, §7.6.
-/

public section

namespace TauCeti

universe u v w x₁ x₂

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} {B : Type x₁} {B' : Type x₂}

/-! ### Conversion between `NormalCrystal` and seminormal `AbstractCrystal` -/

namespace NormalCrystal

/-- View a `NormalCrystal P b B` as an `AbstractCrystal` over the simple roots and coroots of
`(P, b)`. -/
def toAbstractCrystal (c : NormalCrystal P b B) :
    AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B where
  wt := c.wt
  e := c.e
  f := c.f
  ε i x := ((c.ε i x : ℤ) : WithBot ℤ)
  φ i x := ((c.φ i x : ℤ) : WithBot ℤ)
  φ_eq i x := by
    have hsub := c.φ_sub_ε i x
    simp only [LinearMap.flip_apply, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some := c.wt_of_e_eq_some
  ε_of_e_eq_some {i x y} he := by
    have hε := c.ε_of_e_eq_some he
    simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_e_eq_some {i x y} he := by
    have hφ := c.φ_of_e_eq_some he
    simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  e_eq_none_of_φ_eq_bot hbot := absurd hbot WithBot.coe_ne_bot
  f_eq_none_of_φ_eq_bot hbot := absurd hbot WithBot.coe_ne_bot

@[simp]
theorem toAbstractCrystal_wt (c : NormalCrystal P b B) :
    c.toAbstractCrystal.wt = c.wt := (rfl)

@[simp]
theorem toAbstractCrystal_e (c : NormalCrystal P b B) :
    c.toAbstractCrystal.e = c.e := (rfl)

@[simp]
theorem toAbstractCrystal_f (c : NormalCrystal P b B) :
    c.toAbstractCrystal.f = c.f := (rfl)

@[simp]
theorem toAbstractCrystal_ε (c : NormalCrystal P b B) (i : b.support) (x : B) :
    c.toAbstractCrystal.ε i x = ((c.ε i x : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem toAbstractCrystal_φ (c : NormalCrystal P b B) (i : b.support) (x : B) :
    c.toAbstractCrystal.φ i x = ((c.φ i x : ℤ) : WithBot ℤ) := (rfl)

/-- Every `NormalCrystal` yields a seminormal `AbstractCrystal`. -/
theorem isSeminormal_toAbstractCrystal (c : NormalCrystal P b B) :
    c.toAbstractCrystal.IsSeminormal where
  ε_nonneg i x := WithBot.coe_le_coe.mpr (Int.natCast_nonneg (c.ε i x))
  φ_nonneg i x := WithBot.coe_le_coe.mpr (Int.natCast_nonneg (c.φ i x))
  ε_eq_zero_iff i x := by
    rw [toAbstractCrystal_ε, ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero]
    exact c.ε_eq_zero_iff
  φ_eq_zero_iff i x := by
    rw [toAbstractCrystal_φ, ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero]
    exact c.φ_eq_zero_iff

end NormalCrystal

namespace AbstractCrystal

/-- View a seminormal `AbstractCrystal` over the simple roots and coroots of `(P, b)` as a
`NormalCrystal P b B`. -/
def toNormalCrystal
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) : NormalCrystal P b B where
  wt := c.wt
  e := c.e
  f := c.f
  ε i x := ((c.ε i x).unbotD 0).toNat
  φ i x := ((c.φ i x).unbotD 0).toNat
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some := c.wt_of_e_eq_some
  ε_eq_zero_iff {i x} := by
    obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
    rw [← hc.ε_eq_zero_iff i x, hn, WithBot.unbotD_coe, Int.toNat_natCast,
      ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero]
  ε_of_e_eq_some {i x y} he := by
    obtain ⟨nx, hnx⟩ := hc.exists_nat_ε i x
    obtain ⟨ny, hny⟩ := hc.exists_nat_ε i y
    have hε := c.ε_of_e_eq_some he
    rw [hnx, hny, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj] at hε
    simp only [hnx, hny, WithBot.unbotD_coe, Int.toNat_natCast]
    omega
  φ_eq_zero_iff {i x} := by
    obtain ⟨n, hn⟩ := hc.exists_nat_φ i x
    rw [← hc.φ_eq_zero_iff i x, hn, WithBot.unbotD_coe, Int.toNat_natCast,
      ← WithBot.coe_zero, WithBot.coe_inj, Int.natCast_eq_zero]
  φ_sub_ε i x := by
    obtain ⟨nε, hnε⟩ := hc.exists_nat_ε i x
    obtain ⟨nφ, hnφ⟩ := hc.exists_nat_φ i x
    have hφ := c.φ_eq i x
    rw [hnε, hnφ, LinearMap.flip_apply, ← WithBot.coe_add, WithBot.coe_inj] at hφ
    simp only [hnε, hnφ, WithBot.unbotD_coe, Int.toNat_natCast]
    omega

@[simp]
theorem toNormalCrystal_wt
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) : (c.toNormalCrystal hc).wt = c.wt := (rfl)

@[simp]
theorem toNormalCrystal_e
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) : (c.toNormalCrystal hc).e = c.e := (rfl)

@[simp]
theorem toNormalCrystal_f
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) : (c.toNormalCrystal hc).f = c.f := (rfl)

@[simp]
theorem coe_toNormalCrystal_ε
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) (i : b.support) (x : B) :
    (((c.toNormalCrystal hc).ε i x : ℤ) : WithBot ℤ) = c.ε i x := by
  obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
  simp [toNormalCrystal, hn]

@[simp]
theorem coe_toNormalCrystal_φ
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) (i : b.support) (x : B) :
    (((c.toNormalCrystal hc).φ i x : ℤ) : WithBot ℤ) = c.φ i x := by
  obtain ⟨n, hn⟩ := hc.exists_nat_φ i x
  simp [toNormalCrystal, hn]

/-- Converting a seminormal `AbstractCrystal` to a `NormalCrystal` and back is the identity. -/
@[simp]
theorem toAbstractCrystal_toNormalCrystal
    (c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B)
    (hc : c.IsSeminormal) : (c.toNormalCrystal hc).toAbstractCrystal = c := by
  ext <;> simp

end AbstractCrystal

namespace NormalCrystal

/-- Converting a `NormalCrystal` to a seminormal `AbstractCrystal` and back is the identity. -/
@[simp]
theorem toNormalCrystal_toAbstractCrystal (c : NormalCrystal P b B) :
    c.toAbstractCrystal.toNormalCrystal c.isSeminormal_toAbstractCrystal = c := by
  ext <;> simp [AbstractCrystal.toNormalCrystal]

/-- `NormalCrystal P b B` is in bijection with seminormal `AbstractCrystal`s on `B` over the
simple roots and coroots of `(P, b)`. -/
def equivSeminormalAbstractCrystal :
    NormalCrystal P b B ≃
      {c : AbstractCrystal (fun i : b.support => P.root i)
        (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B // c.IsSeminormal} where
  toFun c := ⟨c.toAbstractCrystal, c.isSeminormal_toAbstractCrystal⟩
  invFun c := c.val.toNormalCrystal c.property
  left_inv c := c.toNormalCrystal_toAbstractCrystal
  right_inv c := Subtype.ext (AbstractCrystal.toAbstractCrystal_toNormalCrystal c.val c.property)

@[simp]
theorem equivSeminormalAbstractCrystal_apply (c : NormalCrystal P b B) :
    (equivSeminormalAbstractCrystal c).val = c.toAbstractCrystal := (rfl)

@[simp]
theorem equivSeminormalAbstractCrystal_symm_apply
    (c : {c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B // c.IsSeminormal}) :
    equivSeminormalAbstractCrystal.symm c = c.val.toNormalCrystal c.property := (rfl)

/-! ### Compatibility with tensor products and duality -/

/-- The embedding `NormalCrystal → AbstractCrystal` commutes with tensor products. -/
theorem toAbstractCrystal_tensor (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    (c.tensor d).toAbstractCrystal = c.toAbstractCrystal.tensor d.toAbstractCrystal := by
  ext x
  · simp
  · simp only [toAbstractCrystal_e, tensor_e, AbstractCrystal.tensor_e, toAbstractCrystal_ε,
      toAbstractCrystal_φ, WithBot.coe_le_coe, Int.ofNat_le]
  · simp only [toAbstractCrystal_ε, AbstractCrystal.tensor_ε, toAbstractCrystal_wt]
    rw [tensor_ε_eq_max]
    simp only [LinearMap.flip_apply, sub_eq_add_neg, ← WithBot.coe_add, WithBot.coe_max]

/-- The embedding `NormalCrystal → AbstractCrystal` commutes with duality. -/
theorem toAbstractCrystal_dual (c : NormalCrystal P b B) :
    c.dual.toAbstractCrystal = c.toAbstractCrystal.dual := by
  ext <;> simp [NormalCrystal.dual_wt, NormalCrystal.dual_e, NormalCrystal.dual_ε]

end NormalCrystal

namespace AbstractCrystal

/-- Converting a tensor product of seminormal abstract crystals to a `NormalCrystal` gives the
tensor product of the conversions. -/
theorem toNormalCrystal_tensor
    {c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B}
    {d : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B'}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (c.tensor d).toNormalCrystal (hc.tensor hd) =
      (c.toNormalCrystal hc).tensor (d.toNormalCrystal hd) := by
  apply NormalCrystal.equivSeminormalAbstractCrystal.injective
  apply Subtype.ext
  simp [NormalCrystal.toAbstractCrystal_tensor]

/-- Converting the dual of a seminormal abstract crystal to a `NormalCrystal` gives the dual of
the conversion. -/
theorem toNormalCrystal_dual
    {c : AbstractCrystal (fun i : b.support => P.root i)
      (fun i : b.support => P.toLinearMap.flip (P.coroot i)) B}
    (hc : c.IsSeminormal) :
    c.dual.toNormalCrystal hc.dual = (c.toNormalCrystal hc).dual := by
  apply NormalCrystal.equivSeminormalAbstractCrystal.injective
  apply Subtype.ext
  simp [NormalCrystal.toAbstractCrystal_dual]

end AbstractCrystal

/-! ### Compatibility with morphisms and isomorphisms -/

namespace NormalCrystal

namespace StrictHom

variable {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- View a `NormalCrystal.StrictHom` as a total strict morphism of abstract crystals. -/
def toAbstractCrystalHom (ψ : NormalCrystal.StrictHom c d) :
    AbstractCrystal.Hom c.toAbstractCrystal d.toAbstractCrystal where
  toFun x := some (ψ x)
  wt_of_eq_some := fun hxy => by cases hxy; exact ψ.wt_apply _
  ε_of_eq_some i := fun hxy => by cases hxy; simp [ψ.ε_apply i _]
  e_of_eq_some i := fun h1 h2 h3 => by
    cases h1; cases h3
    rw [toAbstractCrystal_e] at h2 ⊢
    rw [ψ.e_apply, h2, Option.map_some]

@[simp]
theorem toAbstractCrystalHom_apply (ψ : NormalCrystal.StrictHom c d) (x : B) :
    ψ.toAbstractCrystalHom x = some (ψ x) := (rfl)

theorem toAbstractCrystalHom_isStrict (ψ : NormalCrystal.StrictHom c d) :
    ψ.toAbstractCrystalHom.IsStrict :=
  ⟨fun i x => by simp [Option.map_eq_bind], fun i x => by simp [Option.map_eq_bind]⟩

end StrictHom

/-- `NormalCrystal.StrictHom c d` is equivalent to total strict morphisms
`AbstractCrystal.Hom c.toAbstractCrystal d.toAbstractCrystal`. -/
def strictHomEquivAbstractCrystalHom (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    NormalCrystal.StrictHom c d ≃
      {ψ : AbstractCrystal.Hom c.toAbstractCrystal d.toAbstractCrystal //
        ψ.IsStrict ∧ ∀ x, (ψ x).isSome} where
  toFun ψ := ⟨ψ.toAbstractCrystalHom, ψ.toAbstractCrystalHom_isStrict, fun _ => rfl⟩
  invFun ψ :=
    { toFun := fun x => (ψ.val x).get (ψ.property.2 x)
      wt_toFun := fun x => ψ.val.wt_of_eq_some (Option.some_get _).symm
      e_toFun := fun i x => by
        have h1 := ψ.property.1.e_bind i x
        have hx : ψ.val x = some ((ψ.val x).get (ψ.property.2 x)) := (Option.some_get _).symm
        rw [hx, Option.bind_some] at h1
        simp only [toAbstractCrystal_e] at h1
        rw [h1]
        cases hcx : c.e i x with
        | none => rfl
        | some x' =>
          have hx' : ψ.val x' = some ((ψ.val x').get (ψ.property.2 x')) :=
            (Option.some_get _).symm
          rw [Option.bind_some, hx', Option.map_some] }
  left_inv _ := StrictHom.ext fun _ => rfl
  right_inv _ := Subtype.ext (AbstractCrystal.Hom.ext fun _ => Option.some_get _)

@[simp]
theorem strictHomEquivAbstractCrystalHom_apply (c : NormalCrystal P b B)
    (d : NormalCrystal P b B') (ψ : NormalCrystal.StrictHom c d) :
    (strictHomEquivAbstractCrystalHom c d ψ).val = ψ.toAbstractCrystalHom := (rfl)

@[simp]
theorem strictHomEquivAbstractCrystalHom_symm_apply (c : NormalCrystal P b B)
    (d : NormalCrystal P b B')
    (ψ : {ψ : AbstractCrystal.Hom c.toAbstractCrystal d.toAbstractCrystal //
      ψ.IsStrict ∧ ∀ x, (ψ x).isSome}) (x : B) :
    (strictHomEquivAbstractCrystalHom c d).symm ψ x = (ψ.val x).get (ψ.property.2 x) := (rfl)

namespace StrictIso

variable {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- View a `NormalCrystal.StrictIso` as an `AbstractCrystal.Iso`. -/
def toAbstractCrystalIso (ψ : NormalCrystal.StrictIso c d) :
    AbstractCrystal.Iso c.toAbstractCrystal d.toAbstractCrystal where
  toEquiv := ψ.toEquiv
  wt_toFun := ψ.wt_apply
  ε_toFun i x := by simp [ψ.ε_apply]
  e_toFun := ψ.e_apply

@[simp]
theorem toAbstractCrystalIso_apply (ψ : NormalCrystal.StrictIso c d) (x : B) :
    ψ.toAbstractCrystalIso x = ψ x := (rfl)

end StrictIso

/-- `NormalCrystal.StrictIso c d` is equivalent to
`AbstractCrystal.Iso c.toAbstractCrystal d.toAbstractCrystal`. -/
def strictIsoEquivAbstractCrystalIso (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    NormalCrystal.StrictIso c d ≃
      AbstractCrystal.Iso c.toAbstractCrystal d.toAbstractCrystal where
  toFun := StrictIso.toAbstractCrystalIso
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      wt_toFun := ψ.wt_apply
      e_toFun := ψ.e_apply }
  left_inv _ := StrictIso.ext fun _ => rfl
  right_inv _ := AbstractCrystal.Iso.ext fun _ => rfl

@[simp]
theorem strictIsoEquivAbstractCrystalIso_apply (c : NormalCrystal P b B)
    (d : NormalCrystal P b B') (ψ : NormalCrystal.StrictIso c d) :
    strictIsoEquivAbstractCrystalIso c d ψ = ψ.toAbstractCrystalIso := (rfl)

@[simp]
theorem strictIsoEquivAbstractCrystalIso_symm_apply (c : NormalCrystal P b B)
    (d : NormalCrystal P b B')
    (ψ : AbstractCrystal.Iso c.toAbstractCrystal d.toAbstractCrystal) (x : B) :
    (strictIsoEquivAbstractCrystalIso c d).symm ψ x = ψ x := (rfl)

end NormalCrystal

end TauCeti
