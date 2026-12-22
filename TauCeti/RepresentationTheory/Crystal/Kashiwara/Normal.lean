/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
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
finite type with the root datum and base that Mathlib attaches to its Cartan matrix
(`TauCeti.CartanDatum.IsFiniteType.baseEquiv`).

For such a bijection, `TauCeti.NormalCrystal.equivSeminormal` is a bijection between the normal
crystals over `(P, b)` and the seminormal crystals over `D` on a type `B`. It keeps the weight map
and the root operators, and casts string lengths to `ℤ ∪ {−∞}`. It carries tensor products to
tensor products, both being taken in Kashiwara's tie convention, and duals to duals. The strict
morphisms of normal crystals correspond to the morphisms of Kashiwara crystals that send no
element to `0`, and strict isomorphisms to strict isomorphisms.

## Main definitions

* `TauCeti.CartanDatum.BaseEquiv`: an identification of the simple roots, simple coroots and
  pairing of a Cartan datum with those of a based root datum.
* `TauCeti.CartanDatum.IsFiniteType.baseEquiv`: the identification for a datum of finite type.
* `TauCeti.NormalCrystal.toKashiwara`: the Kashiwara crystal of a normal crystal.
* `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal`: the normal crystal of a seminormal
  Kashiwara crystal.
* `TauCeti.NormalCrystal.equivSeminormal`: the resulting bijection.
* `TauCeti.NormalCrystal.StrictHom.equivKashiwara`,
  `TauCeti.NormalCrystal.StrictIso.equivKashiwara`: the bijections on strict morphisms and on
  strict isomorphisms.

## Main results

* `TauCeti.NormalCrystal.isSeminormal_toKashiwara`: the crystal of a normal crystal is seminormal.
* `TauCeti.NormalCrystal.toKashiwara_tensor`, `TauCeti.NormalCrystal.toKashiwara_dual`:
  compatibility with tensor products and duals, with the converse statements
  `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal_tensor` and
  `TauCeti.KashiwaraCrystal.IsSeminormal.toNormalCrystal_dual`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2–§7.4.
-/

public section

namespace TauCeti

variable {ι κ X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### Cartan data and based root data -/

/-- An identification of the simple roots, simple coroots and pairing of a Cartan datum `D` with
those of a root datum `P` with base `b`: a bijection `σ` from the index type of `D` to the simple
roots of `b` such that `αᵢ` and `hᵢ` are the root and coroot of `P` with index `σ i`, where the
pairing of `P` is that of `D`. -/
structure CartanDatum.BaseEquiv (D : CartanDatum ι X Y) {P : RootDatum κ X Y} (b : P.Base) extends
    ι ≃ b.support where
  /-- The two pairings agree. -/
  toLinearMap_eq : P.toLinearMap = D.pairing
  /-- The simple roots agree. -/
  root_toFun (i : ι) : P.root (toFun i) = D.root i
  /-- The simple coroots agree. -/
  coroot_toFun (i : ι) : P.coroot (toFun i) = D.coroot i

namespace CartanDatum

namespace BaseEquiv

variable {D : CartanDatum ι X Y} {P : RootDatum κ X Y} {b : P.Base}

instance : EquivLike (D.BaseEquiv b) ι b.support where
  coe σ := σ.toFun
  inv σ := σ.invFun
  left_inv σ := σ.left_inv
  right_inv σ := σ.right_inv
  coe_injective' σ τ h _ := by
    obtain ⟨σ, _, _, _⟩ := σ
    obtain ⟨τ, _, _, _⟩ := τ
    congr
    exact Equiv.coe_fn_injective h

variable (σ : D.BaseEquiv b)

@[simp]
theorem coe_toEquiv : ⇑σ.toEquiv = σ := (rfl)

@[simp]
theorem root_apply (i : ι) : P.root (σ i) = D.root i := σ.root_toFun i

@[simp]
theorem coroot_apply (i : ι) : P.coroot (σ i) = D.coroot i := σ.coroot_toFun i

@[simp]
theorem apply_toEquiv_symm_apply (j : b.support) : σ (σ.toEquiv.symm j) = j :=
  σ.toEquiv.apply_symm_apply j

@[simp]
theorem toEquiv_symm_apply_apply (i : ι) : σ.toEquiv.symm (σ i) = i :=
  σ.toEquiv.symm_apply_apply i

theorem root_toEquiv_symm_apply (j : b.support) : D.root (σ.toEquiv.symm j) = P.root j := by
  rw [← σ.root_apply, apply_toEquiv_symm_apply]

theorem coroot_toEquiv_symm_apply (j : b.support) :
    D.coroot (σ.toEquiv.symm j) = P.coroot j := by
  rw [← σ.coroot_apply, apply_toEquiv_symm_apply]

end BaseEquiv

/-- The simple roots, simple coroots and pairing of a Cartan datum of finite type are those of its
root pairing and base. -/
noncomputable def IsFiniteType.baseEquiv [Fintype ι] [DecidableEq ι] {D : CartanDatum ι X Y}
    (hD : D.IsFiniteType) : D.BaseEquiv hD.base where
  toEquiv := hD.toRealisation.rootPairingBaseEquiv
  toLinearMap_eq := by simp
  root_toFun i := by simp
  coroot_toFun i := by simp

@[simp]
theorem IsFiniteType.coe_baseEquiv_apply [Fintype ι] [DecidableEq ι] {D : CartanDatum ι X Y}
    (hD : D.IsFiniteType) (i : ι) :
    (hD.baseEquiv i : hD.toRealisation.idx) = hD.baseIdx i :=
  (hD.toRealisation.val_rootPairingBaseEquiv_apply i).trans
    (hD.toRealisation.baseIdx_apply i).symm

end CartanDatum

variable {D : CartanDatum ι X Y} {P : RootDatum κ X Y} {b : P.Base} (σ : D.BaseEquiv b)
  {B B₁ B₂ : Type*}

/-! ### From normal crystals to Kashiwara crystals -/

namespace NormalCrystal

/-- The **Kashiwara crystal of a normal crystal**: the same weight map and root operators, with
the string lengths regarded as elements of `ℤ ∪ {−∞}`. -/
def toKashiwara (c : NormalCrystal P b B) : KashiwaraCrystal D B where
  wt := c.wt
  e i := c.e (σ i)
  f i := c.f (σ i)
  ε i x := ((c.ε (σ i) x : ℤ) : WithBot ℤ)
  φ i x := ((c.φ (σ i) x : ℤ) : WithBot ℤ)
  φ_eq_ε_add i x := by
    have h := c.φ_sub_ε (σ i) x
    rw [σ.toLinearMap_eq, σ.coroot_apply] at h
    rw [← h, ← WithBot.coe_add, add_sub_cancel]
  f_eq_some_iff := c.f_eq_some_iff
  wt_of_e_eq_some h := by rw [c.wt_of_e_eq_some h, σ.root_apply]
  ε_of_e_eq_some h := by
    rw [← c.ε_of_e_eq_some h]
    norm_cast
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot

section ToKashiwara

variable (c : NormalCrystal P b B) (i : ι) (x : B)

@[simp]
theorem toKashiwara_wt : (c.toKashiwara σ).wt x = c.wt x := (rfl)

@[simp]
theorem toKashiwara_e : (c.toKashiwara σ).e i x = c.e (σ i) x := (rfl)

@[simp]
theorem toKashiwara_f : (c.toKashiwara σ).f i x = c.f (σ i) x := (rfl)

@[simp]
theorem toKashiwara_ε : (c.toKashiwara σ).ε i x = ((c.ε (σ i) x : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem toKashiwara_φ : (c.toKashiwara σ).φ i x = ((c.φ (σ i) x : ℤ) : WithBot ℤ) := (rfl)

/-- The Kashiwara crystal of a normal crystal is seminormal. -/
theorem isSeminormal_toKashiwara : (c.toKashiwara σ).IsSeminormal :=
  KashiwaraCrystal.isSeminormal_iff.2 fun i x => by
    simp only [toKashiwara_ε, toKashiwara_φ, toKashiwara_e, toKashiwara_f, ← c.ε_eq_zero_iff,
      ← c.φ_eq_zero_iff]
    norm_cast
    simp

end ToKashiwara

end NormalCrystal

/-! ### From seminormal Kashiwara crystals to normal crystals -/

namespace KashiwaraCrystal.IsSeminormal

variable {c : KashiwaraCrystal D B} (hc : c.IsSeminormal)

/-- A nonnegative element of `ℤ ∪ {−∞}` is a natural number. -/
private theorem coe_toNat_unbotD {a : WithBot ℤ} (ha : 0 ≤ a) :
    (((a.unbotD 0).toNat : ℤ) : WithBot ℤ) = a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at ha
  | coe n =>
    rw [WithBot.unbotD_coe, Int.toNat_of_nonneg (by exact_mod_cast ha)]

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
    rw [hc.e_eq_none_iff, ← coe_toNat_unbotD (hc.zero_le_ε _ x)]
    norm_cast
  ε_of_e_eq_some {j x y} h := by
    have h' := c.ε_of_e_eq_some h
    rw [← coe_toNat_unbotD (hc.zero_le_ε _ x), ← coe_toNat_unbotD (hc.zero_le_ε _ y)] at h'
    exact_mod_cast h'
  φ_eq_zero_iff {j x} := by
    rw [hc.f_eq_none_iff, ← coe_toNat_unbotD (hc.zero_le_φ _ x)]
    norm_cast
  φ_sub_ε j x := by
    have h := c.φ_eq_ε_add (σ.toEquiv.symm j) x
    rw [← coe_toNat_unbotD (hc.zero_le_ε _ x), ← coe_toNat_unbotD (hc.zero_le_φ _ x),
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
  coe_toNat_unbotD (hc.zero_le_ε _ x)

/-- The string length `φ` of the normal crystal of a seminormal crystal is its string function
`φ`. -/
@[simp]
theorem coe_toNormalCrystal_φ :
    (((hc.toNormalCrystal σ).φ j x : ℤ) : WithBot ℤ) = c.φ (σ.toEquiv.symm j) x :=
  coe_toNat_unbotD (hc.zero_le_φ _ x)

@[simp]
theorem toKashiwara_toNormalCrystal : (hc.toNormalCrystal σ).toKashiwara σ = c := by
  ext <;> simp

end KashiwaraCrystal.IsSeminormal

namespace NormalCrystal

@[simp]
theorem toNormalCrystal_toKashiwara (c : NormalCrystal P b B) :
    (c.isSeminormal_toKashiwara σ).toNormalCrystal σ = c := by
  ext <;> simp

/-- **Normal crystals are seminormal Kashiwara crystals**: when the simple roots, simple coroots
and pairing of the Cartan datum `D` are those of the based root datum `(P, b)`, the normal
crystals over `(P, b)` on a type `B` correspond to the seminormal crystals over `D` on `B`, with
the same weight map, root operators and string functions. -/
def equivSeminormal : NormalCrystal P b B ≃ {c : KashiwaraCrystal D B // c.IsSeminormal} where
  toFun c := ⟨c.toKashiwara σ, c.isSeminormal_toKashiwara σ⟩
  invFun c := c.property.toNormalCrystal σ
  left_inv c := c.toNormalCrystal_toKashiwara σ
  right_inv c := Subtype.ext (c.property.toKashiwara_toNormalCrystal σ)

@[simp]
theorem coe_equivSeminormal_apply (c : NormalCrystal P b B) :
    (equivSeminormal σ c : KashiwaraCrystal D B) = c.toKashiwara σ := (rfl)

@[simp]
theorem equivSeminormal_symm_apply (c : {c : KashiwaraCrystal D B // c.IsSeminormal}) :
    (equivSeminormal σ).symm c = c.property.toNormalCrystal σ := (rfl)

theorem toKashiwara_injective :
    Function.Injective (toKashiwara σ : NormalCrystal P b B → KashiwaraCrystal D B) :=
  Subtype.val_injective.comp (equivSeminormal σ).injective

@[simp]
theorem toKashiwara_inj {c d : NormalCrystal P b B} :
    c.toKashiwara σ = d.toKashiwara σ ↔ c = d :=
  (toKashiwara_injective σ).eq_iff

/-- A Kashiwara crystal comes from a normal crystal exactly when it is seminormal. -/
theorem exists_toKashiwara_eq_iff {c : KashiwaraCrystal D B} :
    (∃ d : NormalCrystal P b B, d.toKashiwara σ = c) ↔ c.IsSeminormal :=
  ⟨by rintro ⟨d, rfl⟩; exact d.isSeminormal_toKashiwara σ,
    fun hc => ⟨hc.toNormalCrystal σ, hc.toKashiwara_toNormalCrystal σ⟩⟩

/-! ### Tensor products and duals -/

/-- **The two tensor products agree**: the Kashiwara crystal of a tensor product of normal
crystals is the tensor product of their Kashiwara crystals. Both use the convention in which, on a
tie, the raising operator acts on the left factor and the lowering operator on the right one. -/
theorem toKashiwara_tensor (c : NormalCrystal P b B₁) (d : NormalCrystal P b B₂) :
    (c.tensor d).toKashiwara σ = (c.toKashiwara σ).tensor (d.toKashiwara σ) := by
  refine KashiwaraCrystal.ext (funext fun x => by simp) (funext₂ fun i x => ?_)
    (funext₂ fun i x => ?_)
  · simp [tensor_e, KashiwaraCrystal.tensor_e]
  · rw [toKashiwara_ε, tensor_ε_eq_max, σ.toLinearMap_eq, σ.coroot_apply, sub_eq_add_neg,
      WithBot.coe_max, WithBot.coe_add]
    simp

/-- The Kashiwara crystal of the dual of a normal crystal is the dual of its Kashiwara crystal. -/
theorem toKashiwara_dual (c : NormalCrystal P b B) :
    c.dual.toKashiwara σ = (c.toKashiwara σ).dual := by
  ext <;> simp

end NormalCrystal

namespace KashiwaraCrystal.IsSeminormal

/-- The normal crystal of a tensor product of seminormal crystals is the tensor product of their
normal crystals. -/
theorem toNormalCrystal_tensor {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (hc.tensor hd).toNormalCrystal σ = (hc.toNormalCrystal σ).tensor (hd.toNormalCrystal σ) :=
  NormalCrystal.toKashiwara_injective σ (by simp [NormalCrystal.toKashiwara_tensor])

/-- The normal crystal of the dual of a seminormal crystal is the dual of its normal crystal. -/
theorem toNormalCrystal_dual {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    (isSeminormal_dual_iff.2 hc).toNormalCrystal σ = (hc.toNormalCrystal σ).dual :=
  NormalCrystal.toKashiwara_injective σ (by simp [NormalCrystal.toKashiwara_dual])

end KashiwaraCrystal.IsSeminormal

/-! ### Strict morphisms -/

namespace NormalCrystal

variable {c : NormalCrystal P b B₁} {d : NormalCrystal P b B₂}

/-- The morphism of Kashiwara crystals given by a strict morphism of normal crystals. -/
def StrictHom.toKashiwara (ψ : StrictHom c d) :
    KashiwaraCrystal.Hom (c.toKashiwara σ) (d.toKashiwara σ) where
  toFun x := some (ψ x)
  wt_of_toFun_eq_some h := by simp [← Option.some_injective _ h]
  ε_of_toFun_eq_some h := by simp [← Option.some_injective _ h]
  f_of_toFun_eq_some hf h h' := by
    rw [toKashiwara_f] at hf ⊢
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', ψ.f_apply, hf, Option.map_some]

@[simp]
theorem StrictHom.toKashiwara_apply (ψ : StrictHom c d) (x : B₁) :
    ψ.toKashiwara σ x = some (ψ x) := (rfl)

/-- The morphism of Kashiwara crystals given by a strict morphism of normal crystals is strict. -/
theorem StrictHom.isStrict_toKashiwara (ψ : StrictHom c d) : (ψ.toKashiwara σ).IsStrict :=
  KashiwaraCrystal.Hom.isStrict_of_isSeminormal (c.isSeminormal_toKashiwara σ)
    (d.isSeminormal_toKashiwara σ) _ fun x => by simp

/-- **Strict morphisms of normal crystals are the morphisms of their Kashiwara crystals that send
no element to `0`.** Such a morphism is automatically strict. -/
def StrictHom.equivKashiwara :
    StrictHom c d ≃
      {ψ : KashiwaraCrystal.Hom (c.toKashiwara σ) (d.toKashiwara σ) // ∀ x, ψ x ≠ none} where
  toFun ψ := ⟨ψ.toKashiwara σ, fun x => by simp⟩
  invFun ψ :=
    { toFun x := (ψ.val x).get (Option.isSome_iff_ne_none.2 (ψ.property x))
      wt_toFun x := ψ.val.wt_of_apply_eq_some (Option.some_get _).symm
      e_toFun j x := by
        have h := (KashiwaraCrystal.Hom.isStrict_of_isSeminormal (c.isSeminormal_toKashiwara σ)
          (d.isSeminormal_toKashiwara σ) ψ.val ψ.property).map_e (σ.toEquiv.symm j) x
        rw [← Option.some_get (Option.isSome_iff_ne_none.2 (ψ.property x)), Option.bind_some,
          toKashiwara_e, toKashiwara_e, σ.apply_toEquiv_symm_apply] at h
        rw [← h]
        cases c.e j x <;> simp }
  left_inv ψ := StrictHom.ext fun x => by simp
  right_inv ψ := Subtype.ext (KashiwaraCrystal.Hom.ext fun _ =>
    (StrictHom.toKashiwara_apply σ _ _).trans (Option.some_get _))

@[simp]
theorem StrictHom.coe_equivKashiwara_apply (ψ : StrictHom c d) :
    (StrictHom.equivKashiwara σ ψ : KashiwaraCrystal.Hom (c.toKashiwara σ) (d.toKashiwara σ)) =
      ψ.toKashiwara σ := (rfl)

/-- The value of the strict morphism of normal crystals given by a morphism of Kashiwara crystals
that sends no element to `0`. -/
@[simp]
theorem StrictHom.some_equivKashiwara_symm_apply
    (ψ : {ψ : KashiwaraCrystal.Hom (c.toKashiwara σ) (d.toKashiwara σ) // ∀ x, ψ x ≠ none})
    (x : B₁) : some ((StrictHom.equivKashiwara σ).symm ψ x) = ψ.val x :=
  Option.some_get _

/-- **Strict isomorphisms of normal crystals are the strict isomorphisms of their Kashiwara
crystals**, with the same underlying bijection. -/
def StrictIso.equivKashiwara :
    StrictIso c d ≃ KashiwaraCrystal.StrictIso (c.toKashiwara σ) (d.toKashiwara σ) where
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
theorem StrictIso.equivKashiwara_apply (ψ : StrictIso c d) (x : B₁) :
    StrictIso.equivKashiwara σ ψ x = ψ x := (rfl)

@[simp]
theorem StrictIso.equivKashiwara_symm_apply
    (ψ : KashiwaraCrystal.StrictIso (c.toKashiwara σ) (d.toKashiwara σ)) (x : B₁) :
    (StrictIso.equivKashiwara σ).symm ψ x = ψ x := (rfl)

end NormalCrystal

end TauCeti
