/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor
public import TauCeti.RepresentationTheory.Crystal.Tensor

/-!
# Comparison between seminormal Kashiwara crystals and `NormalCrystal`

Over a root datum `P : RootDatum ι X Y` with base `b : P.Base`, let `D : CartanDatum b.support X Y'`
be any Cartan datum whose simple roots and simple-coroot pairings agree with `(P, b)`:
`D.root i = P.root i` and `D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i)`. This file
shows that a `NormalCrystal` over `(P, b)` is the same object as a seminormal `KashiwaraCrystal`
over `D`:

* `TauCeti.NormalCrystal.toKashiwaraCrystal` embeds any `NormalCrystal P b B` as a seminormal
  `KashiwaraCrystal D B`;
* `TauCeti.KashiwaraCrystal.toNormalCrystal` recovers a `NormalCrystal P b B` from any seminormal
  `KashiwaraCrystal D B`;
* `TauCeti.NormalCrystal.equivSeminormalKashiwaraCrystal` is the resulting bijection between
  `NormalCrystal P b B` and seminormal `KashiwaraCrystal D B`s;
* the correspondence commutes with tensor products
  (`TauCeti.NormalCrystal.toKashiwaraCrystal_tensor`,
  `TauCeti.KashiwaraCrystal.toNormalCrystal_tensor`) and duality
  (`TauCeti.NormalCrystal.toKashiwaraCrystal_dual`,
  `TauCeti.KashiwaraCrystal.toNormalCrystal_dual`), and induces equivalences between
  `NormalCrystal.StrictHom` / `NormalCrystal.StrictIso` and total strict morphisms / isomorphisms
  of Kashiwara crystals (`TauCeti.NormalCrystal.strictHomEquivKashiwaraCrystalHom`,
  `TauCeti.NormalCrystal.strictIsoEquivKashiwaraCrystalIso`).

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2–7.4, §7.6.
-/

public section

namespace TauCeti

universe u v w w' x₁ x₂

variable {ι : Type u} {X : Type v} {Y : Type w} {Y' : Type w'}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Y']
  {P : RootDatum ι X Y} {b : P.Base} {B : Type x₁} {B' : Type x₂}

/-! ### Conversion between `NormalCrystal` and seminormal `KashiwaraCrystal` -/

namespace NormalCrystal

/-- View a `NormalCrystal P b B` as a `KashiwaraCrystal` over a Cartan datum `D` compatible with
the simple roots and coroots of `(P, b)`. -/
def toKashiwaraCrystal (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) : KashiwaraCrystal D B where
  wt := c.wt
  e := c.e
  f := c.f
  ε i x := ((c.ε i x : ℤ) : WithBot ℤ)
  φ i x := ((c.φ i x : ℤ) : WithBot ℤ)
  φ_eq_ε_add i x := by
    have hsub := c.φ_sub_ε i x
    rw [hpair]
    norm_cast
    omega
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some {i x y} he := by
    rw [hroot]
    exact c.wt_of_e_eq_some he
  ε_of_e_eq_some {i x y} he := by
    have hε := c.ε_of_e_eq_some he
    norm_cast
  e_eq_none_of_ε_eq_bot hbot := absurd hbot WithBot.coe_ne_bot

@[simp]
theorem toKashiwaraCrystal_wt (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (c.toKashiwaraCrystal D hroot hpair).wt = c.wt := (rfl)

@[simp]
theorem toKashiwaraCrystal_e (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (c.toKashiwaraCrystal D hroot hpair).e = c.e := (rfl)

@[simp]
theorem toKashiwaraCrystal_f (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (c.toKashiwaraCrystal D hroot hpair).f = c.f := (rfl)

@[simp]
theorem toKashiwaraCrystal_ε (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (i : b.support) (x : B) :
    (c.toKashiwaraCrystal D hroot hpair).ε i x = ((c.ε i x : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem toKashiwaraCrystal_φ (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (i : b.support) (x : B) :
    (c.toKashiwaraCrystal D hroot hpair).φ i x = ((c.φ i x : ℤ) : WithBot ℤ) := (rfl)

/-- Every `NormalCrystal` yields a seminormal `KashiwaraCrystal`. -/
theorem isSeminormal_toKashiwaraCrystal (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (c.toKashiwaraCrystal D hroot hpair).IsSeminormal where
  ε_nonneg i x := by simp only [toKashiwaraCrystal_ε]; norm_cast; exact Nat.zero_le _
  φ_nonneg i x := by simp only [toKashiwaraCrystal_φ]; norm_cast; exact Nat.zero_le _
  ε_eq_zero_iff i x := by
    simp only [toKashiwaraCrystal_ε, toKashiwaraCrystal_e, ← c.ε_eq_zero_iff]
    norm_cast
  φ_eq_zero_iff i x := by
    simp only [toKashiwaraCrystal_φ, toKashiwaraCrystal_f, ← c.φ_eq_zero_iff]
    norm_cast

end NormalCrystal

namespace KashiwaraCrystal

private lemma IsSeminormal.coe_toNat_unbotD_ε {D : CartanDatum ι X Y'}
    {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (i : ι) (x : B) :
    ((((c.ε i x).unbotD 0).toNat : ℤ) : WithBot ℤ) = c.ε i x := by
  obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
  simp [hn]

private lemma IsSeminormal.coe_toNat_unbotD_φ {D : CartanDatum ι X Y'}
    {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (i : ι) (x : B) :
    ((((c.φ i x).unbotD 0).toNat : ℤ) : WithBot ℤ) = c.φ i x := by
  simpa using hc.dual.coe_toNat_unbotD_ε i x

/-- View a seminormal `KashiwaraCrystal` over a Cartan datum `D` compatible with `(P, b)` as a
`NormalCrystal P b B`. -/
def toNormalCrystal {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) : NormalCrystal P b B where
  wt := c.wt
  e := c.e
  f := c.f
  ε i x := ((c.ε i x).unbotD 0).toNat
  φ i x := ((c.φ i x).unbotD 0).toNat
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some {i x y} he := by
    rw [← hroot i]
    exact c.wt_of_e_eq_some he
  ε_eq_zero_iff {i x} := by
    rw [← hc.ε_eq_zero_iff i x, ← hc.coe_toNat_unbotD_ε i x]
    norm_cast
  ε_of_e_eq_some {i x y} he := by
    have hε := c.ε_of_e_eq_some he
    rw [← hc.coe_toNat_unbotD_ε i x, ← hc.coe_toNat_unbotD_ε i y] at hε
    norm_cast at hε
  φ_eq_zero_iff {i x} := by
    rw [← hc.φ_eq_zero_iff i x, ← hc.coe_toNat_unbotD_φ i x]
    norm_cast
  φ_sub_ε i x := by
    have hφ := c.φ_eq_ε_add i x
    rw [← hc.coe_toNat_unbotD_φ i x, ← hc.coe_toNat_unbotD_ε i x, hpair] at hφ
    norm_cast at hφ
    omega

@[simp]
theorem toNormalCrystal_wt {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) :
    (c.toNormalCrystal hroot hpair hc).wt = c.wt := (rfl)

@[simp]
theorem toNormalCrystal_e {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) :
    (c.toNormalCrystal hroot hpair hc).e = c.e := (rfl)

@[simp]
theorem toNormalCrystal_f {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) :
    (c.toNormalCrystal hroot hpair hc).f = c.f := (rfl)

@[simp]
theorem coe_toNormalCrystal_ε {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) (i : b.support) (x : B) :
    (((c.toNormalCrystal hroot hpair hc).ε i x : ℤ) : WithBot ℤ) = c.ε i x :=
  hc.coe_toNat_unbotD_ε i x

@[simp]
theorem coe_toNormalCrystal_φ {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) (i : b.support) (x : B) :
    (((c.toNormalCrystal hroot hpair hc).φ i x : ℤ) : WithBot ℤ) = c.φ i x :=
  hc.coe_toNat_unbotD_φ i x

/-- Converting a seminormal `KashiwaraCrystal` to a `NormalCrystal` and back is the identity. -/
@[simp]
theorem toKashiwaraCrystal_toNormalCrystal {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : KashiwaraCrystal D B) (hc : c.IsSeminormal) :
    (c.toNormalCrystal hroot hpair hc).toKashiwaraCrystal D hroot hpair = c := by
  ext <;> simp

end KashiwaraCrystal

namespace NormalCrystal

/-- Converting a `NormalCrystal` to a seminormal `KashiwaraCrystal` and back is the identity. -/
@[simp]
theorem toNormalCrystal_toKashiwaraCrystal (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (c.toKashiwaraCrystal D hroot hpair).toNormalCrystal hroot hpair
      (c.isSeminormal_toKashiwaraCrystal D hroot hpair) = c := by
  ext <;> simp [KashiwaraCrystal.toNormalCrystal]

/-- `NormalCrystal P b B` is in bijection with seminormal `KashiwaraCrystal D B`s for any
Cartan datum `D` compatible with `(P, b)`. -/
def equivSeminormalKashiwaraCrystal (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i)) :
    NormalCrystal P b B ≃ {c : KashiwaraCrystal D B // c.IsSeminormal} where
  toFun c := ⟨c.toKashiwaraCrystal D hroot hpair, c.isSeminormal_toKashiwaraCrystal D hroot hpair⟩
  invFun c := c.val.toNormalCrystal hroot hpair c.property
  left_inv c := c.toNormalCrystal_toKashiwaraCrystal D hroot hpair
  right_inv c :=
    Subtype.ext (KashiwaraCrystal.toKashiwaraCrystal_toNormalCrystal hroot hpair c.val c.property)

@[simp]
theorem equivSeminormalKashiwaraCrystal_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    (equivSeminormalKashiwaraCrystal D hroot hpair c).val =
      c.toKashiwaraCrystal D hroot hpair := (rfl)

@[simp]
theorem equivSeminormalKashiwaraCrystal_symm_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : {c : KashiwaraCrystal D B // c.IsSeminormal}) :
    (equivSeminormalKashiwaraCrystal D hroot hpair).symm c =
      c.val.toNormalCrystal hroot hpair c.property := (rfl)

/-! ### Compatibility with tensor products and duality -/

/-- The embedding `NormalCrystal → KashiwaraCrystal` commutes with tensor products. -/
theorem toKashiwaraCrystal_tensor (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    (c.tensor d).toKashiwaraCrystal D hroot hpair =
      (c.toKashiwaraCrystal D hroot hpair).tensor (d.toKashiwaraCrystal D hroot hpair) := by
  ext x
  · simp
  · simp only [toKashiwaraCrystal_e, tensor_e, KashiwaraCrystal.tensor_e, toKashiwaraCrystal_ε,
      toKashiwaraCrystal_φ, WithBot.coe_le_coe, Int.ofNat_le]
  · simp only [toKashiwaraCrystal_ε, KashiwaraCrystal.tensor_ε, toKashiwaraCrystal_wt]
    rw [tensor_ε_eq_max, hpair]
    simp only [sub_eq_add_neg, ← WithBot.coe_add, WithBot.coe_max]

/-- The embedding `NormalCrystal → KashiwaraCrystal` commutes with duality. -/
theorem toKashiwaraCrystal_dual (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) :
    c.dual.toKashiwaraCrystal D hroot hpair = (c.toKashiwaraCrystal D hroot hpair).dual := by
  ext <;> simp [NormalCrystal.dual_wt, NormalCrystal.dual_e, NormalCrystal.dual_ε]

end NormalCrystal

namespace KashiwaraCrystal

/-- Converting a tensor product of seminormal Kashiwara crystals to a `NormalCrystal` gives the
tensor product of the conversions. -/
theorem toNormalCrystal_tensor {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (c.tensor d).toNormalCrystal hroot hpair (hc.tensor hd) =
      (c.toNormalCrystal hroot hpair hc).tensor (d.toNormalCrystal hroot hpair hd) := by
  apply (NormalCrystal.equivSeminormalKashiwaraCrystal D hroot hpair).injective
  apply Subtype.ext
  simp [NormalCrystal.toKashiwaraCrystal_tensor]

/-- Converting the dual of a seminormal Kashiwara crystal to a `NormalCrystal` gives the dual of
the conversion. -/
theorem toNormalCrystal_dual {D : CartanDatum b.support X Y'}
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    c.dual.toNormalCrystal hroot hpair hc.dual = (c.toNormalCrystal hroot hpair hc).dual := by
  apply (NormalCrystal.equivSeminormalKashiwaraCrystal D hroot hpair).injective
  apply Subtype.ext
  simp [NormalCrystal.toKashiwaraCrystal_dual]

end KashiwaraCrystal

/-! ### Compatibility with morphisms and isomorphisms -/

namespace NormalCrystal

namespace StrictHom

variable {D : CartanDatum b.support X Y'}
  {hroot : ∀ i : b.support, D.root i = P.root i}
  {hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i)}
  {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- View a `NormalCrystal.StrictHom` as a total strict morphism of Kashiwara crystals. -/
def toKashiwaraCrystalHom (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (ψ : NormalCrystal.StrictHom c d) :
    KashiwaraCrystal.Hom (c.toKashiwaraCrystal D hroot hpair)
      (d.toKashiwaraCrystal D hroot hpair) where
  toFun x := some (ψ x)
  wt_of_eq_some := fun hxy => by cases hxy; simp
  ε_of_eq_some i := fun hxy => by cases hxy; simp [ψ.ε_apply i _]
  e_of_eq_some i := fun h1 h2 h3 => by
    cases h1; cases h3
    rw [toKashiwaraCrystal_e] at h2 ⊢
    rw [ψ.e_apply, h2, Option.map_some]

@[simp]
theorem toKashiwaraCrystalHom_apply (ψ : NormalCrystal.StrictHom c d) (x : B) :
    ψ.toKashiwaraCrystalHom D hroot hpair x = some (ψ x) := (rfl)

theorem toKashiwaraCrystalHom_isStrict (ψ : NormalCrystal.StrictHom c d) :
    (ψ.toKashiwaraCrystalHom D hroot hpair).IsStrict :=
  ⟨fun i x => by simp [Option.map_eq_bind], fun i x => by simp [Option.map_eq_bind]⟩

end StrictHom

/-- `NormalCrystal.StrictHom c d` is equivalent to total strict morphisms
`KashiwaraCrystal.Hom (c.toKashiwaraCrystal D …) (d.toKashiwaraCrystal D …)`. -/
def strictHomEquivKashiwaraCrystalHom (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    NormalCrystal.StrictHom c d ≃
      {ψ : KashiwaraCrystal.Hom (c.toKashiwaraCrystal D hroot hpair)
        (d.toKashiwaraCrystal D hroot hpair) // ψ.IsStrict ∧ ∀ x, (ψ x).isSome} where
  toFun ψ := ⟨ψ.toKashiwaraCrystalHom D hroot hpair,
    ψ.toKashiwaraCrystalHom_isStrict (hroot := hroot) (hpair := hpair), fun _ => by simp⟩
  invFun ψ :=
    { toFun := ψ.val.totalMap ψ.property.2
      wt_toFun := fun x => by simpa using ψ.val.wt_totalMap ψ.property.2 x
      e_toFun := fun i x => by simpa using ψ.property.1.e_totalMap ψ.property.2 i x }
  left_inv ψ := StrictHom.ext fun x =>
    Option.some.inj (((ψ.toKashiwaraCrystalHom D hroot hpair).some_totalMap
      (fun _ => by simp) x).trans
      (ψ.toKashiwaraCrystalHom_apply (D := D) (hroot := hroot) (hpair := hpair) x))
  right_inv ψ :=
    Subtype.ext (KashiwaraCrystal.Hom.ext fun x => ψ.val.some_totalMap ψ.property.2 x)

@[simp]
theorem strictHomEquivKashiwaraCrystalHom_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B') (ψ : NormalCrystal.StrictHom c d) :
    (strictHomEquivKashiwaraCrystalHom D hroot hpair c d ψ).val =
      ψ.toKashiwaraCrystalHom D hroot hpair := (rfl)

@[simp]
theorem strictHomEquivKashiwaraCrystalHom_symm_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B')
    (ψ : {ψ : KashiwaraCrystal.Hom (c.toKashiwaraCrystal D hroot hpair)
      (d.toKashiwaraCrystal D hroot hpair) // ψ.IsStrict ∧ ∀ x, (ψ x).isSome}) (x : B) :
    (strictHomEquivKashiwaraCrystalHom D hroot hpair c d).symm ψ x =
      ψ.val.totalMap ψ.property.2 x := (rfl)

namespace StrictIso

variable {c : NormalCrystal P b B} {d : NormalCrystal P b B'}

/-- View a `NormalCrystal.StrictIso` as a `KashiwaraCrystal.Iso`. -/
def toKashiwaraCrystalIso (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (ψ : NormalCrystal.StrictIso c d) :
    KashiwaraCrystal.Iso (c.toKashiwaraCrystal D hroot hpair)
      (d.toKashiwaraCrystal D hroot hpair) where
  toEquiv := ψ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp [ψ.ε_apply]
  e_toFun i x := by simp

@[simp]
theorem toKashiwaraCrystalIso_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (ψ : NormalCrystal.StrictIso c d) (x : B) :
    ψ.toKashiwaraCrystalIso D hroot hpair x = ψ x := (rfl)

end StrictIso

/-- `NormalCrystal.StrictIso c d` is equivalent to
`KashiwaraCrystal.Iso (c.toKashiwaraCrystal D …) (d.toKashiwaraCrystal D …)`. -/
def strictIsoEquivKashiwaraCrystalIso (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B') :
    NormalCrystal.StrictIso c d ≃
      KashiwaraCrystal.Iso (c.toKashiwaraCrystal D hroot hpair)
        (d.toKashiwaraCrystal D hroot hpair) where
  toFun := StrictIso.toKashiwaraCrystalIso D hroot hpair
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      wt_toFun := fun x => by
        simpa only [toKashiwaraCrystal_wt, Equiv.toFun_as_coe,
          KashiwaraCrystal.Iso.coe_toEquiv] using ψ.wt_apply x
      e_toFun := fun i x => by
        simpa only [toKashiwaraCrystal_e, Equiv.toFun_as_coe,
          KashiwaraCrystal.Iso.coe_toEquiv] using ψ.e_apply i x }
  left_inv _ := StrictIso.ext fun _ => rfl
  right_inv _ := KashiwaraCrystal.Iso.ext fun _ => rfl

@[simp]
theorem strictIsoEquivKashiwaraCrystalIso_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B') (ψ : NormalCrystal.StrictIso c d) :
    strictIsoEquivKashiwaraCrystalIso D hroot hpair c d ψ =
      ψ.toKashiwaraCrystalIso D hroot hpair := (rfl)

@[simp]
theorem strictIsoEquivKashiwaraCrystalIso_symm_apply (D : CartanDatum b.support X Y')
    (hroot : ∀ i : b.support, D.root i = P.root i)
    (hpair : ∀ (x : X) (i : b.support), D.pairing x (D.coroot i) = P.toLinearMap x (P.coroot i))
    (c : NormalCrystal P b B) (d : NormalCrystal P b B')
    (ψ : KashiwaraCrystal.Iso (c.toKashiwaraCrystal D hroot hpair)
      (d.toKashiwaraCrystal D hroot hpair)) (x : B) :
    (strictIsoEquivKashiwaraCrystalIso D hroot hpair c d).symm ψ x = ψ x := (rfl)

end NormalCrystal

end TauCeti
