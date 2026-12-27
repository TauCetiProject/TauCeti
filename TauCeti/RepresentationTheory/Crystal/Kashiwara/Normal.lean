/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Int.WithBot
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Component
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual
public import TauCeti.RepresentationTheory.Crystal.Tensor

/-!
# Seminormal Kashiwara crystals and normal crystals

There are two notions of crystal in the library. A `TauCeti.KashiwaraCrystal D B` lives over a
symmetrizable Cartan datum `D` and has string functions with values in `ℤ ∪ {−∞}`. A
`TauCeti.NormalCrystal P b B` lives over a root datum `P` with a base `b`, and its string
functions are the lengths of its strings, as natural numbers. This file proves that the second
notion is the seminormal case of the first, whenever both make sense.

They both make sense when the simple roots, simple coroots and pairing of `D` are those of
`(P, b)`. This is recorded by `TauCeti.CartanDatum.BaseEquiv D b`, a bijection from the index type
of `D` to the simple roots of `b` compatible with these data. The main example is a datum `D` of
finite type with the root datum and base of Mathlib's realization of its transposed Cartan matrix on
the given lattices `X` and `Y` (`TauCeti.CartanDatum.IsFiniteType.baseEquiv`).

For such a bijection, `TauCeti.NormalCrystal.equivSeminormal` is a bijection between the normal
crystals over `(P, b)` and the seminormal crystals over `D` on a type `B`. It keeps the weight map
and the root operators, and casts string lengths to `ℤ ∪ {−∞}`. It carries tensor products to
tensor products, both being taken in Kashiwara's tie convention, and duals to duals. The strict
morphisms of normal crystals correspond to the morphisms of Kashiwara crystals that send no
element to `0`, and strict isomorphisms to strict isomorphisms.

## Main definitions

* `TauCeti.NormalCrystal.toKashiwaraCrystal`: the Kashiwara crystal of a normal crystal.
* `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal`: the normal crystal of a seminormal
  Kashiwara crystal.
* `TauCeti.NormalCrystal.equivSeminormal`: the resulting bijection.
* `TauCeti.NormalCrystal.StrictHom.equivKashiwaraHom`,
  `TauCeti.NormalCrystal.StrictIso.equivKashiwaraStrictIso`: the bijections on strict
  morphisms and on strict isomorphisms.

## Main results

* `TauCeti.NormalCrystal.isSeminormal_toKashiwaraCrystal`: the crystal of a normal crystal is
  seminormal.
* `TauCeti.NormalCrystal.toKashiwaraCrystal_tensor`,
  `TauCeti.NormalCrystal.toKashiwaraCrystal_dual`:
  compatibility with tensor products and duals, with the converse statements
  `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal_tensor` and
  `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal_dual`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2–§7.4.
-/

public section

namespace TauCeti

variable {ι κ X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

variable {D : CartanDatum ι X Y} {P : RootDatum κ X Y} {b : P.Base} (σ : D.BaseEquiv b)
  {B B₁ B₂ : Type*}

/-! ### From normal crystals to Kashiwara crystals -/

namespace NormalCrystal

/-- The **Kashiwara crystal of a normal crystal**: the same weight map and root operators, with
the string lengths regarded as elements of `ℤ ∪ {−∞}`. -/
def toKashiwaraCrystal (c : NormalCrystal P b B) : KashiwaraCrystal D B where
  wt := c.wt
  e i := c.e (σ i)
  f i := c.f (σ i)
  ε i x := ((c.ε (σ i) x : ℤ) : WithBot ℤ)
  φ i x := ((c.φ (σ i) x : ℤ) : WithBot ℤ)
  φ_eq_ε_add i x := by
    rw [← (c.φ_sub_ε (σ i) x).trans (σ.coroot'_apply i (c.wt x)), ← WithBot.coe_add, add_sub_cancel]
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some h := by rw [c.wt_of_e_eq_some h, σ.root_apply]
  ε_of_e_eq_some h := by
    rw [← c.ε_of_e_eq_some h]
    norm_cast
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section ToKashiwara

variable (c : NormalCrystal P b B) (i : ι) (x : B)

@[simp]
theorem toKashiwaraCrystal_wt : (c.toKashiwaraCrystal σ).wt x = c.wt x := (rfl)

@[simp]
theorem toKashiwaraCrystal_e : (c.toKashiwaraCrystal σ).e i x = c.e (σ i) x := (rfl)

@[simp]
theorem toKashiwaraCrystal_f : (c.toKashiwaraCrystal σ).f i x = c.f (σ i) x := (rfl)

@[simp]
theorem toKashiwaraCrystal_ε :
    (c.toKashiwaraCrystal σ).ε i x = ((c.ε (σ i) x : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem toKashiwaraCrystal_φ :
    (c.toKashiwaraCrystal σ).φ i x = ((c.φ (σ i) x : ℤ) : WithBot ℤ) := (rfl)

/-- The Kashiwara crystal of a normal crystal is seminormal. -/
@[simp]
theorem isSeminormal_toKashiwaraCrystal : (c.toKashiwaraCrystal σ).IsSeminormal :=
  KashiwaraCrystal.isSeminormal_iff.2 fun i x => by
    simp only [toKashiwaraCrystal_ε, toKashiwaraCrystal_φ, toKashiwaraCrystal_e,
      toKashiwaraCrystal_f, ← c.ε_eq_zero_iff, ← c.φ_eq_zero_iff]
    norm_cast
    simp

/-- The crystal graph of a normal crystal is that of its Kashiwara crystal. -/
@[simp]
theorem graph_toKashiwaraCrystal : (c.toKashiwaraCrystal σ).graph = c.graph := by
  ext x y
  simp only [KashiwaraCrystal.graph_adj_iff, graph_adj_iff, toKashiwaraCrystal_e,
    (EquivLike.surjective σ).exists]

end ToKashiwara

end NormalCrystal

/-! ### From seminormal Kashiwara crystals to normal crystals -/

namespace KashiwaraCrystal.IsSeminormal

variable {c : KashiwaraCrystal D B} (hc : c.IsSeminormal)

/-- The **normal crystal of a seminormal Kashiwara crystal**: the same weight map and root
operators, with the string functions, which are nonnegative integers, regarded as natural
numbers. -/
def toNormalCrystal : NormalCrystal P b B where
  wt := c.wt
  e j := c.e (σ.toEquiv.symm j)
  f j := c.f (σ.toEquiv.symm j)
  ε j x := ((c.ε (σ.toEquiv.symm j) x).unbotD 0).toNat
  φ j x := ((c.φ (σ.toEquiv.symm j) x).unbotD 0).toNat
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some h := by rw [c.wt_of_e_eq_some h, σ.root_toEquiv_symm_apply]
  ε_eq_zero_iff {j x} := by
    rw [hc.e_eq_none_iff, ← WithBot.coe_toNat_unbotD (hc.zero_le_ε _ x)]
    norm_cast
  ε_of_e_eq_some {j x y} h := by
    have h' := c.ε_of_e_eq_some h
    rw [← WithBot.coe_toNat_unbotD (hc.zero_le_ε _ x),
      ← WithBot.coe_toNat_unbotD (hc.zero_le_ε _ y)] at h'
    exact_mod_cast h'
  φ_eq_zero_iff {j x} := by
    rw [hc.f_eq_none_iff, ← WithBot.coe_toNat_unbotD (hc.zero_le_φ _ x)]
    norm_cast
  φ_sub_ε j x := by
    have h := c.φ_eq_ε_add (σ.toEquiv.symm j) x
    rw [← WithBot.coe_toNat_unbotD (hc.zero_le_ε _ x),
      ← WithBot.coe_toNat_unbotD (hc.zero_le_φ _ x),
      σ.coroot_toEquiv_symm_apply, ← σ.toLinearMap_eq, ← WithBot.coe_add, WithBot.coe_inj] at h
    rw [h, add_sub_cancel_left]

variable (j : b.support) (x : B)

@[simp]
theorem toNormalCrystal_wt : (hc.toNormalCrystal σ).wt x = c.wt x := (rfl)

@[simp]
theorem toNormalCrystal_e :
    (hc.toNormalCrystal σ).e j x = c.e (σ.toEquiv.symm j) x := (rfl)

@[simp]
theorem toNormalCrystal_f :
    (hc.toNormalCrystal σ).f j x = c.f (σ.toEquiv.symm j) x := (rfl)

/-- The string length `ε` of the normal crystal of a seminormal crystal is its string function
`ε`. -/
@[simp]
theorem coe_toNormalCrystal_ε :
    (((hc.toNormalCrystal σ).ε j x : ℤ) : WithBot ℤ) = c.ε (σ.toEquiv.symm j) x :=
  -- by definition, the string length on the left is `((c.ε _ x).unbotD 0).toNat`
  WithBot.coe_toNat_unbotD (hc.zero_le_ε _ x)

/-- The string length `φ` of the normal crystal of a seminormal crystal is its string function
`φ`. -/
@[simp]
theorem coe_toNormalCrystal_φ :
    (((hc.toNormalCrystal σ).φ j x : ℤ) : WithBot ℤ) = c.φ (σ.toEquiv.symm j) x :=
  -- by definition, the string length on the left is `((c.φ _ x).unbotD 0).toNat`
  WithBot.coe_toNat_unbotD (hc.zero_le_φ _ x)

@[simp]
theorem toKashiwaraCrystal_toNormalCrystal : (hc.toNormalCrystal σ).toKashiwaraCrystal σ = c := by
  ext <;> simp

end KashiwaraCrystal.IsSeminormal

namespace NormalCrystal

@[simp]
theorem toNormalCrystal_toKashiwaraCrystal (c : NormalCrystal P b B) :
    (c.isSeminormal_toKashiwaraCrystal σ).toNormalCrystal σ = c := by
  ext <;> simp

/-- **Normal crystals are seminormal Kashiwara crystals**: when the simple roots, simple coroots
and pairing of the Cartan datum `D` are those of the based root datum `(P, b)`, the normal
crystals over `(P, b)` on a type `B` correspond to the seminormal crystals over `D` on `B`, with
the same weight map, root operators and string functions. -/
def equivSeminormal : NormalCrystal P b B ≃ {c : KashiwaraCrystal D B // c.IsSeminormal} where
  toFun c := ⟨c.toKashiwaraCrystal σ, c.isSeminormal_toKashiwaraCrystal σ⟩
  invFun c := c.property.toNormalCrystal σ
  left_inv c := c.toNormalCrystal_toKashiwaraCrystal σ
  right_inv c := Subtype.ext (c.property.toKashiwaraCrystal_toNormalCrystal σ)

@[simp]
theorem coe_equivSeminormal_apply (c : NormalCrystal P b B) :
    (equivSeminormal σ c : KashiwaraCrystal D B) = c.toKashiwaraCrystal σ := (rfl)

@[simp]
theorem equivSeminormal_symm_apply (c : {c : KashiwaraCrystal D B // c.IsSeminormal}) :
    (equivSeminormal σ).symm c = c.property.toNormalCrystal σ := (rfl)

theorem toKashiwaraCrystal_injective :
    Function.Injective (toKashiwaraCrystal σ : NormalCrystal P b B → KashiwaraCrystal D B) :=
  Subtype.val_injective.comp (equivSeminormal σ).injective

@[simp]
theorem toKashiwaraCrystal_inj {c d : NormalCrystal P b B} :
    c.toKashiwaraCrystal σ = d.toKashiwaraCrystal σ ↔ c = d :=
  (toKashiwaraCrystal_injective σ).eq_iff

/-- A Kashiwara crystal comes from a normal crystal exactly when it is seminormal. -/
theorem exists_toKashiwaraCrystal_eq_iff {c : KashiwaraCrystal D B} :
    (∃ d : NormalCrystal P b B, d.toKashiwaraCrystal σ = c) ↔ c.IsSeminormal :=
  ⟨by rintro ⟨d, rfl⟩; exact d.isSeminormal_toKashiwaraCrystal σ,
    fun hc => ⟨hc.toNormalCrystal σ, hc.toKashiwaraCrystal_toNormalCrystal σ⟩⟩

/-! ### Tensor products and duals -/

/-- **The two tensor products agree**: the Kashiwara crystal of a tensor product of normal
crystals is the tensor product of their Kashiwara crystals. Both use the convention in which, on a
tie, the raising operator acts on the left factor and the lowering operator on the right one. -/
@[simp]
theorem toKashiwaraCrystal_tensor (c : NormalCrystal P b B₁) (d : NormalCrystal P b B₂) :
    (c.tensor d).toKashiwaraCrystal σ =
      (c.toKashiwaraCrystal σ).tensor (d.toKashiwaraCrystal σ) := by
  refine KashiwaraCrystal.ext (funext fun x => by simp) (funext₂ fun i x => ?_)
    (funext₂ fun i x => ?_)
  · simp [tensor_e, KashiwaraCrystal.tensor_e]
  · have h : P.toLinearMap (c.wt x.1) (P.coroot (σ i)) = _ := σ.coroot'_apply i (c.wt x.1)
    rw [toKashiwaraCrystal_ε, tensor_ε_eq_max, h, sub_eq_add_neg, WithBot.coe_max, WithBot.coe_add]
    simp

/-- The Kashiwara crystal of the dual of a normal crystal is the dual of its Kashiwara crystal. -/
@[simp]
theorem toKashiwaraCrystal_dual (c : NormalCrystal P b B) :
    c.dual.toKashiwaraCrystal σ = (c.toKashiwaraCrystal σ).dual := by
  ext <;> simp

end NormalCrystal

namespace KashiwaraCrystal.IsSeminormal

/-- The normal crystal of a tensor product of seminormal crystals is the tensor product of their
normal crystals. -/
@[simp]
theorem toNormalCrystal_tensor {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (hc.tensor hd).toNormalCrystal σ = (hc.toNormalCrystal σ).tensor (hd.toNormalCrystal σ) :=
  NormalCrystal.toKashiwaraCrystal_injective σ (by simp)

/-- The normal crystal of the dual of a seminormal crystal is the dual of its normal crystal. -/
@[simp]
theorem toNormalCrystal_dual {c : KashiwaraCrystal D B} (hc : c.dual.IsSeminormal) :
    hc.toNormalCrystal σ = ((isSeminormal_dual_iff.1 hc).toNormalCrystal σ).dual :=
  NormalCrystal.toKashiwaraCrystal_injective σ (by simp)

end KashiwaraCrystal.IsSeminormal

/-! ### Strict morphisms -/

namespace NormalCrystal

variable {B₃ : Type*} {c : NormalCrystal P b B₁} {d : NormalCrystal P b B₂}
  {g : NormalCrystal P b B₃}

/-- The morphism of Kashiwara crystals given by a strict morphism of normal crystals. -/
def StrictHom.toKashiwaraHom (ψ : StrictHom c d) :
    KashiwaraCrystal.Hom (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ) where
  toFun x := some (ψ x)
  wt_of_toFun_eq_some h := by simp [← Option.some_injective _ h]
  ε_of_toFun_eq_some h := by simp [← Option.some_injective _ h]
  f_of_toFun_eq_some hf h h' := by
    rw [toKashiwaraCrystal_f] at hf ⊢
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', ψ.f_apply, hf, Option.map_some]

@[simp]
theorem StrictHom.toKashiwaraHom_apply (ψ : StrictHom c d) (x : B₁) :
    ψ.toKashiwaraHom σ x = some (ψ x) := (rfl)

@[simp]
theorem StrictHom.toKashiwaraHom_id :
    (StrictHom.id c).toKashiwaraHom σ = KashiwaraCrystal.Hom.id (c.toKashiwaraCrystal σ) :=
  KashiwaraCrystal.Hom.ext fun x => by simp

@[simp]
theorem StrictHom.toKashiwaraHom_comp (χ : StrictHom d g) (ψ : StrictHom c d) :
    (χ.comp ψ).toKashiwaraHom σ = (χ.toKashiwaraHom σ).comp (ψ.toKashiwaraHom σ) :=
  KashiwaraCrystal.Hom.ext fun x => by simp

/-- The morphism of Kashiwara crystals given by a strict morphism of normal crystals is strict. -/
theorem StrictHom.isStrict_toKashiwaraHom (ψ : StrictHom c d) : (ψ.toKashiwaraHom σ).IsStrict :=
  KashiwaraCrystal.Hom.isStrict_of_isSeminormal (c.isSeminormal_toKashiwaraCrystal σ)
    (d.isSeminormal_toKashiwaraCrystal σ) _ fun x => by simp

/-- **Strict morphisms of normal crystals are the morphisms of their Kashiwara crystals that send
no element to `0`.** Such a morphism is automatically strict. -/
def StrictHom.equivKashiwaraHom :
    StrictHom c d ≃
      {ψ : KashiwaraCrystal.Hom (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ) //
        ∀ x, ψ x ≠ none} where
  toFun ψ := ⟨ψ.toKashiwaraHom σ, fun x => by simp⟩
  invFun ψ :=
    { toFun x := (ψ.val x).get (Option.isSome_iff_ne_none.2 (ψ.property x))
      wt_toFun x := ψ.val.wt_of_apply_eq_some (Option.some_get _).symm
      e_toFun j x := by
        have h := (KashiwaraCrystal.Hom.isStrict_of_isSeminormal
          (c.isSeminormal_toKashiwaraCrystal σ) (d.isSeminormal_toKashiwaraCrystal σ) ψ.val
          ψ.property).map_e (σ.toEquiv.symm j) x
        rw [← Option.some_get (Option.isSome_iff_ne_none.2 (ψ.property x)), Option.bind_some,
          toKashiwaraCrystal_e, toKashiwaraCrystal_e, σ.apply_toEquiv_symm_apply] at h
        rw [← h]
        cases c.e j x <;> simp }
  left_inv ψ := StrictHom.ext fun x => by simp
  right_inv ψ := Subtype.ext (KashiwaraCrystal.Hom.ext fun _ =>
    (StrictHom.toKashiwaraHom_apply σ _ _).trans (Option.some_get _))

@[simp]
theorem StrictHom.coe_equivKashiwaraHom_apply (ψ : StrictHom c d) :
    (StrictHom.equivKashiwaraHom σ ψ :
        KashiwaraCrystal.Hom (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ)) =
      ψ.toKashiwaraHom σ := (rfl)

/-- The value of the strict morphism of normal crystals given by a morphism of Kashiwara crystals
that sends no element to `0`. -/
@[simp]
theorem StrictHom.some_equivKashiwaraHom_symm_apply
    (ψ : {ψ : KashiwaraCrystal.Hom (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ) //
      ∀ x, ψ x ≠ none})
    (x : B₁) : some ((StrictHom.equivKashiwaraHom σ).symm ψ x) = ψ.val x :=
  -- by definition, the inverse bijection takes the value `(ψ.val x).get _` at `x`
  Option.some_get _

/-- **Strict isomorphisms of normal crystals are the strict isomorphisms of their Kashiwara
crystals**, with the same underlying bijection. -/
def StrictIso.equivKashiwaraStrictIso :
    StrictIso c d ≃
      KashiwaraCrystal.StrictIso (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ) where
  -- by definition, `toKashiwaraCrystal σ` keeps `wt`, and its operator `e i` is `e (σ i)`
  toFun ψ :=
    { toEquiv := ψ.toEquiv
      wt_toFun := ψ.wt_toFun
      ε_toFun i x := congrArg (fun n : ℕ => ((n : ℤ) : WithBot ℤ))
        (c.ε_apply_eq_of_e_map d (ψ.e_toFun (σ i)) x)
      e_toFun i := ψ.e_toFun (σ i) }
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      wt_toFun := ψ.wt_toFun
      e_toFun j x := by simpa using ψ.e_apply (σ.toEquiv.symm j) x }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem StrictIso.equivKashiwaraStrictIso_apply (ψ : StrictIso c d) (x : B₁) :
    StrictIso.equivKashiwaraStrictIso σ ψ x = ψ x := (rfl)

@[simp]
theorem StrictIso.equivKashiwaraStrictIso_symm_apply
    (ψ : KashiwaraCrystal.StrictIso (c.toKashiwaraCrystal σ) (d.toKashiwaraCrystal σ)) (x : B₁) :
    (StrictIso.equivKashiwaraStrictIso σ).symm ψ x = ψ x := (rfl)

@[simp]
theorem StrictIso.equivKashiwaraStrictIso_refl :
    StrictIso.equivKashiwaraStrictIso σ (StrictIso.refl c) =
      KashiwaraCrystal.StrictIso.refl (c.toKashiwaraCrystal σ) :=
  KashiwaraCrystal.StrictIso.ext fun x => by simp

@[simp]
theorem StrictIso.equivKashiwaraStrictIso_symm (ψ : StrictIso c d) :
    StrictIso.equivKashiwaraStrictIso σ ψ.symm = (StrictIso.equivKashiwaraStrictIso σ ψ).symm :=
  KashiwaraCrystal.StrictIso.ext fun x =>
    EquivLike.injective (StrictIso.equivKashiwaraStrictIso σ ψ) (by
      rw [KashiwaraCrystal.StrictIso.apply_symm_apply, StrictIso.equivKashiwaraStrictIso_apply,
        StrictIso.equivKashiwaraStrictIso_apply, StrictIso.apply_symm_apply])

@[simp]
theorem StrictIso.equivKashiwaraStrictIso_trans (ψ : StrictIso c d) (χ : StrictIso d g) :
    StrictIso.equivKashiwaraStrictIso σ (ψ.trans χ) =
      (StrictIso.equivKashiwaraStrictIso σ ψ).trans (StrictIso.equivKashiwaraStrictIso σ χ) :=
  KashiwaraCrystal.StrictIso.ext fun x => by simp

end NormalCrystal

end TauCeti
