/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Option.NAry
public import Mathlib.Logic.Equiv.Option
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor

/-!
# Morphisms of Kashiwara crystals

For crystals `B₁`, `B₂` over a Cartan datum `D` (`TauCeti.KashiwaraCrystal`), a *morphism*
`ψ : B₁ → B₂` in Kashiwara's sense is a map `B₁ ⊔ {0} → B₂ ⊔ {0}` sending `0` to `0` (here a map
`B₁ → Option B₂`, extended to `none` by `Option.bind`) such that

* if `ψ b ≠ 0` then `wt (ψ b) = wt b`, `εᵢ (ψ b) = εᵢ b` and `φᵢ (ψ b) = φᵢ b`;
* if `fᵢ b = b'` and neither `ψ b` nor `ψ b'` is `0`, then `fᵢ (ψ b) = ψ b'` and
  `eᵢ (ψ b') = ψ b`.

A morphism is *strict* if it commutes with all `eᵢ` and `fᵢ` on `B₁ ⊔ {0}`, and an *embedding* if
the induced map `B₁ ⊔ {0} → B₂ ⊔ {0}` is injective. A *strict isomorphism* is a bijection
`B₁ ≃ B₂` preserving weights and the string functions `εᵢ` and commuting with the raising
operators; it then preserves `φᵢ` and commutes with the lowering operators as well, and a strict
morphism whose induced map on `B ⊔ {0}` is bijective is one
(`TauCeti.KashiwaraCrystal.StrictIso.ofBijective`).

Morphisms may send elements, even whole components, to `0`, as the projection `B(∞) → B(λ) ⊔ {0}`
of the theory of crystal bases does. The tensor product is functorial: the tensor product of two
morphisms is a morphism, which is strict, or an embedding, when both factors are. The tensor
product is associative up to a strict isomorphism, and the crystals `T_λ` satisfy
`T_λ ⊗ T_μ ≅ T_(λ+μ)` with `T₀` a unit on both sides.

## Main definitions

* `TauCeti.KashiwaraCrystal.Hom`: morphisms of crystals, with identities and composition.
* `TauCeti.KashiwaraCrystal.Hom.IsStrict`: strict morphisms.
* `TauCeti.KashiwaraCrystal.Hom.IsEmbedding`: embeddings.
* `TauCeti.KashiwaraCrystal.StrictIso`: strict isomorphisms, with inverses and composition.
* `TauCeti.KashiwaraCrystal.transportIso`: the strict isomorphism from a crystal to its transport.
* `TauCeti.KashiwaraCrystal.Hom.tensor`: the tensor product of two morphisms.
* `TauCeti.KashiwaraCrystal.StrictIso.tensorCongr`,
  `TauCeti.KashiwaraCrystal.StrictIso.tensorAssoc`,
  `TauCeti.KashiwaraCrystal.StrictIso.tensorOfWeightZero`,
  `TauCeti.KashiwaraCrystal.StrictIso.ofWeightZeroTensor`,
  `TauCeti.KashiwaraCrystal.StrictIso.ofWeightTensorOfWeight`: the tensor product of strict
  isomorphisms, the associator, the unitors of `T₀` and `T_λ ⊗ T_μ ≅ T_(λ+μ)`.

## Main results

* `TauCeti.KashiwaraCrystal.Hom.isEmbedding_iff`: a morphism is an embedding exactly when it sends
  no element to `0` and is injective.
* `TauCeti.KashiwaraCrystal.StrictIso.eq_transport`: the target of a strict isomorphism is the
  transport of its source.
* `TauCeti.KashiwaraCrystal.StrictIso.ofBijective`: a strict morphism inducing a bijection
  `B₁ ⊔ {0} → B₂ ⊔ {0}` is a strict isomorphism.
* `TauCeti.KashiwaraCrystal.Hom.IsStrict.tensor`, `TauCeti.KashiwaraCrystal.Hom.IsEmbedding.tensor`,
  `TauCeti.KashiwaraCrystal.Hom.tensor_id`, `TauCeti.KashiwaraCrystal.Hom.tensor_comp`:
  functoriality of the tensor product.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, (7.6)–(7.9), §7.3 and
  Example 7.3.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B₁ B₂ B₃ B₄ : Type*}

/-- A **morphism** of crystals `B₁ → B₂` in Kashiwara's sense: a map `B₁ → B₂ ⊔ {0}` (with `none`
standing for `0`) that preserves the weight and the string functions `εᵢ` of every element it
does not send to `0`, and carries `fᵢ b = b'` to `fᵢ (ψ b) = ψ b'` whenever neither `ψ b` nor
`ψ b'` is `0`. It then also preserves `φᵢ` (`TauCeti.KashiwaraCrystal.Hom.φ_of_apply_eq_some`)
and carries `eᵢ b = b'` to `eᵢ (ψ b) = ψ b'`
(`TauCeti.KashiwaraCrystal.Hom.e_of_apply_eq_some`). -/
structure Hom (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂) where
  /-- The underlying map, with `none` standing for `0`. -/
  toFun : B₁ → Option B₂
  /-- A morphism preserves the weight of every element it does not send to `0`. -/
  wt_of_toFun_eq_some {x : B₁} {y : B₂} : toFun x = some y → c₂.wt y = c₁.wt x
  /-- A morphism preserves `εᵢ` of every element it does not send to `0`. -/
  ε_of_toFun_eq_some {i : ι} {x : B₁} {y : B₂} : toFun x = some y → c₂.ε i y = c₁.ε i x
  /-- A morphism commutes with `fᵢ` where neither side is sent to `0`. -/
  f_of_toFun_eq_some {i : ι} {x x' : B₁} {y y' : B₂} :
    c₁.f i x = some x' → toFun x = some y → toFun x' = some y' → c₂.f i y = some y'

namespace Hom

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}
  {c₄ : KashiwaraCrystal D B₄}

instance : FunLike (Hom c₁ c₂) B₁ (Option B₂) where
  coe := toFun
  coe_injective ψ χ h := by cases ψ; cases χ; congr

@[simp]
theorem toFun_eq_coe (ψ : Hom c₁ c₂) : ψ.toFun = ψ := (rfl)

@[simp]
theorem coe_mk (g : B₁ → Option B₂) (hwt hε hf) : ⇑(⟨g, hwt, hε, hf⟩ : Hom c₁ c₂) = g := (rfl)

@[ext]
theorem ext {ψ χ : Hom c₁ c₂} (h : ∀ x, ψ x = χ x) : ψ = χ :=
  DFunLike.ext _ _ h

section Apply

variable (ψ : Hom c₁ c₂) {i : ι} {x x' : B₁} {y y' : B₂}

theorem wt_of_apply_eq_some (h : ψ x = some y) : c₂.wt y = c₁.wt x :=
  ψ.wt_of_toFun_eq_some h

theorem ε_of_apply_eq_some (h : ψ x = some y) : c₂.ε i y = c₁.ε i x :=
  ψ.ε_of_toFun_eq_some h

/-- A morphism preserves `φᵢ` of every element it does not send to `0`. -/
theorem φ_of_apply_eq_some (h : ψ x = some y) : c₂.φ i y = c₁.φ i x := by
  rw [c₂.φ_eq_ε_add, c₁.φ_eq_ε_add, ψ.wt_of_apply_eq_some h, ψ.ε_of_apply_eq_some h]

theorem f_of_apply_eq_some (hf : c₁.f i x = some x') (h : ψ x = some y) (h' : ψ x' = some y') :
    c₂.f i y = some y' :=
  ψ.f_of_toFun_eq_some hf h h'

/-- A morphism commutes with `eᵢ` where neither side is sent to `0`. -/
theorem e_of_apply_eq_some (he : c₁.e i x = some x') (h : ψ x = some y) (h' : ψ x' = some y') :
    c₂.e i y = some y' :=
  c₂.f_eq_some_iff.1 (ψ.f_of_apply_eq_some (c₁.f_eq_some_iff.2 he) h' h)

end Apply

/-! ### Identity and composition -/

variable (c₁) in
/-- The identity morphism. -/
def id : Hom c₁ c₁ where
  toFun := some
  wt_of_toFun_eq_some h := by rw [Option.some_injective _ h]
  ε_of_toFun_eq_some h := by rw [Option.some_injective _ h]
  f_of_toFun_eq_some hf h h' := by rwa [← Option.some_injective _ h, ← Option.some_injective _ h']

@[simp]
theorem id_apply (x : B₁) : Hom.id c₁ x = some x := (rfl)

/-- The composition of morphisms: `χ ∘ ψ` sends `b` to `0` when `ψ b = 0`. -/
def comp (χ : Hom c₂ c₃) (ψ : Hom c₁ c₂) : Hom c₁ c₃ where
  toFun x := (ψ x).bind χ
  wt_of_toFun_eq_some h := by
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
    rw [χ.wt_of_apply_eq_some hy, ψ.wt_of_apply_eq_some hz]
  ε_of_toFun_eq_some h := by
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
    rw [χ.ε_of_apply_eq_some hy, ψ.ε_of_apply_eq_some hz]
  f_of_toFun_eq_some hf h h' := by
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z', hz', hy'⟩ := Option.bind_eq_some_iff.1 h'
    exact χ.f_of_apply_eq_some (ψ.f_of_apply_eq_some hf hz hz') hy hy'

@[simp]
theorem comp_apply (χ : Hom c₂ c₃) (ψ : Hom c₁ c₂) (x : B₁) : χ.comp ψ x = (ψ x).bind χ := (rfl)

@[simp]
theorem comp_id (ψ : Hom c₁ c₂) : ψ.comp (Hom.id c₁) = ψ :=
  ext fun x => by simp

@[simp]
theorem id_comp (ψ : Hom c₁ c₂) : (Hom.id c₂).comp ψ = ψ :=
  ext fun x => by simp

theorem comp_assoc (θ : Hom c₃ c₄) (χ : Hom c₂ c₃) (ψ : Hom c₁ c₂) :
    (θ.comp χ).comp ψ = θ.comp (χ.comp ψ) :=
  ext fun x => by simp [Option.bind_assoc]

/-! ### Strict morphisms -/

/-- A morphism is **strict** if it commutes with every `eᵢ` and every `fᵢ` on `B₁ ⊔ {0}`:
`ψ (eᵢ b) = eᵢ (ψ b)` and `ψ (fᵢ b) = fᵢ (ψ b)`, with `ψ 0 = 0` and `eᵢ 0 = fᵢ 0 = 0`. -/
structure IsStrict (ψ : Hom c₁ c₂) : Prop where
  /-- A strict morphism commutes with the raising operators. -/
  map_e (i : ι) (x : B₁) : (c₁.e i x).bind ψ = (ψ x).bind (c₂.e i)
  /-- A strict morphism commutes with the lowering operators. -/
  map_f (i : ι) (x : B₁) : (c₁.f i x).bind ψ = (ψ x).bind (c₂.f i)

theorem IsStrict.id : (Hom.id c₁).IsStrict where
  map_e i x := by simp
  map_f i x := by simp

theorem IsStrict.comp {χ : Hom c₂ c₃} {ψ : Hom c₁ c₂} (hχ : χ.IsStrict) (hψ : ψ.IsStrict) :
    (χ.comp ψ).IsStrict where
  map_e i x := by
    simp only [comp_apply, ← Option.bind_assoc, hψ.map_e]
    simp only [Option.bind_assoc, hχ.map_e]
  map_f i x := by
    simp only [comp_apply, ← Option.bind_assoc, hψ.map_f]
    simp only [Option.bind_assoc, hχ.map_f]

/-! ### Embeddings -/

/-- A morphism is an **embedding** if the induced map `B₁ ⊔ {0} → B₂ ⊔ {0}` is injective. -/
def IsEmbedding (ψ : Hom c₁ c₂) : Prop :=
  Function.Injective fun o : Option B₁ => o.bind ψ

/-- A morphism is an embedding exactly when it sends no element to `0` and is injective. -/
theorem isEmbedding_iff {ψ : Hom c₁ c₂} :
    ψ.IsEmbedding ↔ (∀ x, ψ x ≠ none) ∧ Function.Injective ψ := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun x y hxy => Option.some_injective _ (h hxy)⟩, ?_⟩
  · exact Option.some_ne_none x (h (by simpa using hx))
  · rintro ⟨hne, hinj⟩ (_ | x) (_ | y) hxy
    · rfl
    · exact absurd hxy.symm (hne y)
    · exact absurd hxy (hne x)
    · exact congrArg some (hinj hxy)

theorem IsEmbedding.id : (Hom.id c₁).IsEmbedding := fun o o' h => by simpa using h

theorem IsEmbedding.comp {χ : Hom c₂ c₃} {ψ : Hom c₁ c₂} (hχ : χ.IsEmbedding)
    (hψ : ψ.IsEmbedding) : (χ.comp ψ).IsEmbedding := by
  have h : (fun o : Option B₁ => o.bind (χ.comp ψ)) =
      (fun o : Option B₂ => o.bind χ) ∘ fun o : Option B₁ => o.bind ψ := by
    funext o
    simp [Option.bind_assoc]
  rw [IsEmbedding, h]
  exact Function.Injective.comp hχ hψ

end Hom

/-! ### Strict isomorphisms -/

/-- A **strict isomorphism** of crystals: a bijection of the underlying types preserving weights
and the string functions `εᵢ` and commuting with the raising operators. It then also preserves
`φᵢ` and commutes with the lowering operators (`TauCeti.KashiwaraCrystal.StrictIso.φ_apply`,
`TauCeti.KashiwaraCrystal.StrictIso.f_apply`), and its inverse is again a strict isomorphism
(`TauCeti.KashiwaraCrystal.StrictIso.symm`). -/
structure StrictIso (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂) extends B₁ ≃ B₂ where
  /-- A strict isomorphism preserves weights. -/
  wt_toFun (x : B₁) : c₂.wt (toFun x) = c₁.wt x
  /-- A strict isomorphism preserves the string functions `εᵢ`. -/
  ε_toFun (i : ι) (x : B₁) : c₂.ε i (toFun x) = c₁.ε i x
  /-- A strict isomorphism commutes with the raising operators. -/
  e_toFun (i : ι) (x : B₁) : c₂.e i (toFun x) = (c₁.e i x).map toFun

/-- The **transport** of a crystal along a bijection `σ` is strictly isomorphic to it, through
`σ`. -/
def transportIso (c : KashiwaraCrystal D B₁) (σ : B₁ ≃ B₂) : StrictIso c (c.transport σ) where
  toEquiv := σ
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp

namespace StrictIso

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {c₃ : KashiwaraCrystal D B₃}

instance : EquivLike (StrictIso c₁ c₂) B₁ B₂ where
  coe ψ := ψ.toFun
  inv ψ := ψ.invFun
  left_inv ψ := ψ.left_inv
  right_inv ψ := ψ.right_inv
  coe_injective' ψ χ h _ := by
    obtain ⟨ψ, _, _, _⟩ := ψ
    obtain ⟨χ, _, _, _⟩ := χ
    congr
    exact Equiv.coe_fn_injective h

@[simp]
theorem coe_toEquiv (ψ : StrictIso c₁ c₂) : ⇑ψ.toEquiv = ψ := (rfl)

@[simp]
theorem coe_mk (g : B₁ ≃ B₂) (hwt hε he) : ⇑(⟨g, hwt, hε, he⟩ : StrictIso c₁ c₂) = g := (rfl)

@[ext]
theorem ext {ψ χ : StrictIso c₁ c₂} (h : ∀ x, ψ x = χ x) : ψ = χ :=
  DFunLike.ext _ _ h

@[simp]
theorem _root_.TauCeti.KashiwaraCrystal.transportIso_apply (c : KashiwaraCrystal D B₁)
    (σ : B₁ ≃ B₂) (x : B₁) : transportIso c σ x = σ x := (rfl)

variable (ψ : StrictIso c₁ c₂) (i : ι) (x : B₁)

@[simp]
theorem wt_apply : c₂.wt (ψ x) = c₁.wt x := ψ.wt_toFun x

@[simp]
theorem ε_apply : c₂.ε i (ψ x) = c₁.ε i x := ψ.ε_toFun i x

@[simp]
theorem e_apply : c₂.e i (ψ x) = (c₁.e i x).map ψ := ψ.e_toFun i x

variable (c₁) in
/-- The identity strict isomorphism. -/
def refl : StrictIso c₁ c₁ where
  toEquiv := Equiv.refl B₁
  wt_toFun _ := rfl
  ε_toFun _ _ := rfl
  e_toFun _ x := by simp

@[simp]
theorem refl_apply : StrictIso.refl c₁ x = x := (rfl)

/-- The inverse of a strict isomorphism. -/
def symm : StrictIso c₂ c₁ where
  toEquiv := ψ.toEquiv.symm
  wt_toFun y := by
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [Equiv.toFun_as_coe, Equiv.symm_apply_apply, coe_toEquiv, wt_apply]
  ε_toFun i y := by
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [Equiv.toFun_as_coe, Equiv.symm_apply_apply, coe_toEquiv, ε_apply]
  e_toFun i y := by
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    rw [Equiv.toFun_as_coe, Equiv.symm_apply_apply, coe_toEquiv, e_apply, Option.map_map]
    simp [← coe_toEquiv, Function.comp_def]

@[simp]
theorem coe_toEquiv_symm : ⇑ψ.toEquiv.symm = ψ.symm := (rfl)

@[simp]
theorem symm_apply_apply : ψ.symm (ψ x) = x := ψ.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (y : B₂) : ψ (ψ.symm y) = y := ψ.toEquiv.apply_symm_apply y

/-- **The target of a strict isomorphism is the transport of its source** along the underlying
bijection. -/
theorem eq_transport : c₂ = c₁.transport ψ.toEquiv := by
  refine KashiwaraCrystal.ext (funext fun y => ?_) (funext₂ fun i y => ?_)
    (funext₂ fun i y => ?_) <;>
  · obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    simp

/-- A strict isomorphism preserves the string functions `φᵢ`. -/
@[simp]
theorem φ_apply : c₂.φ i (ψ x) = c₁.φ i x := by
  rw [c₂.φ_eq_ε_add, c₁.φ_eq_ε_add, wt_apply, ε_apply]

/-- A strict isomorphism commutes with the lowering operators. -/
@[simp]
theorem f_apply : c₂.f i (ψ x) = (c₁.f i x).map ψ := by
  have h := congrArg (fun c => c.f i (ψ x)) ψ.eq_transport
  simp only [transport_f, ← coe_toEquiv, Equiv.symm_apply_apply] at h
  exact h

/-- The composition of strict isomorphisms. -/
def trans (χ : StrictIso c₂ c₃) : StrictIso c₁ c₃ where
  toEquiv := ψ.toEquiv.trans χ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp [Option.map_map, Function.comp_def]

@[simp]
theorem trans_apply (χ : StrictIso c₂ c₃) : ψ.trans χ x = χ (ψ x) := (rfl)

/-- The identity of the underlying type, as a strict isomorphism between equal crystals. -/
def ofEq {c c' : KashiwaraCrystal D B₁} (h : c = c') : StrictIso c c' where
  toEquiv := Equiv.refl B₁
  wt_toFun x := by subst h; rfl
  ε_toFun i x := by subst h; rfl
  e_toFun i x := by subst h; simp

@[simp]
theorem ofEq_apply {c c' : KashiwaraCrystal D B₁} (h : c = c') : StrictIso.ofEq h x = x := (rfl)

/-- The morphism (in the sense of `TauCeti.KashiwaraCrystal.Hom`) underlying a strict
isomorphism; it sends no element to `0`. -/
def toHom : Hom c₁ c₂ where
  toFun x := some (ψ x)
  wt_of_toFun_eq_some h := by rw [← Option.some_injective _ h, wt_apply]
  ε_of_toFun_eq_some h := by rw [← Option.some_injective _ h, ε_apply]
  f_of_toFun_eq_some hf h h' := by
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', f_apply, hf, Option.map_some]

@[simp]
theorem toHom_apply : ψ.toHom x = some (ψ x) := (rfl)

@[simp]
theorem toHom_refl : (StrictIso.refl c₁).toHom = Hom.id c₁ := (rfl)

@[simp]
theorem toHom_trans (χ : StrictIso c₂ c₃) : (ψ.trans χ).toHom = χ.toHom.comp ψ.toHom := (rfl)

theorem isStrict_toHom : ψ.toHom.IsStrict where
  map_e i x := by cases h : c₁.e i x <;> simp [h]
  map_f i x := by cases h : c₁.f i x <;> simp [h]

theorem isEmbedding_toHom : ψ.toHom.IsEmbedding :=
  Hom.isEmbedding_iff.2 ⟨fun x => by simp, fun x y h => ψ.injective (by simpa using h)⟩

/-- **A strict morphism inducing a bijection `B₁ ⊔ {0} → B₂ ⊔ {0}` is a strict isomorphism.** -/
noncomputable def ofBijective (ψ : Hom c₁ c₂) (hψ : ψ.IsStrict)
    (h : Function.Bijective fun o : Option B₁ => o.bind ψ) : StrictIso c₁ c₂ :=
  have hsome (x : B₁) : some ((Equiv.ofBijective _ h).removeNone x) = ψ x := by
    refine Equiv.removeNone_some _ (Option.ne_none_iff_exists'.1 ?_)
    exact (Hom.isEmbedding_iff.1 h.1).1 x
  { toEquiv := (Equiv.ofBijective _ h).removeNone
    wt_toFun x := ψ.wt_of_apply_eq_some (hsome x).symm
    ε_toFun i x := ψ.ε_of_apply_eq_some (hsome x).symm
    e_toFun i x := by
      have he := hψ.map_e i x
      rw [← hsome x, Option.bind_some] at he
      rw [Equiv.toFun_as_coe, ← he]
      cases c₁.e i x <;> simp [hsome] }

@[simp]
theorem toHom_ofBijective (ψ : Hom c₁ c₂) (hψ : ψ.IsStrict)
    (h : Function.Bijective fun o : Option B₁ => o.bind ψ) : (ofBijective ψ hψ h).toHom = ψ :=
  Hom.ext fun x => Equiv.removeNone_some _
    (Option.ne_none_iff_exists'.1 ((Hom.isEmbedding_iff.1 h.1).1 x))

end StrictIso

/-! ### Tensor products of morphisms -/

namespace Hom

variable {B₅ B₆ : Type*} {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂}
  {d₁ : KashiwaraCrystal D B₃} {d₂ : KashiwaraCrystal D B₄} {e₁ : KashiwaraCrystal D B₅}
  {e₂ : KashiwaraCrystal D B₆}

/-- The tensor product of two morphisms commutes with `fᵢ` where neither side is sent to `0`. -/
private lemma tensor_f_of_map₂_eq_some (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) {i : ι}
    {x x' : B₁ × B₂} {y y' : B₃ × B₄} (hf : (c₁.tensor c₂).f i x = some x')
    (h : Option.map₂ Prod.mk (ψ₁ x.1) (ψ₂ x.2) = some y)
    (h' : Option.map₂ Prod.mk (ψ₁ x'.1) (ψ₂ x'.2) = some y') :
    (d₁.tensor d₂).f i y = some y' := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := Option.map₂_eq_some_iff.1 h
  obtain ⟨y₁', y₂', h₁', h₂', rfl⟩ := Option.map₂_eq_some_iff.1 h'
  rw [Option.mem_def] at h₁ h₂ h₁' h₂'
  have hcond : d₂.ε i y₂ < d₁.φ i y₁ ↔ c₂.ε i x₂ < c₁.φ i x₁ := by
    rw [ψ₁.φ_of_apply_eq_some h₁, ψ₂.ε_of_apply_eq_some h₂]
  by_cases hx : c₂.ε i x₂ < c₁.φ i x₁
  · rw [tensor_f_of_lt hx] at hf
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain rfl := Option.some_injective _ (h₂.symm.trans h₂')
    rw [tensor_f_of_lt (hcond.2 hx), ψ₁.f_of_apply_eq_some hz h₁ h₁', Option.map_some]
  · rw [tensor_f_of_le (not_lt.1 hx)] at hf
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain rfl := Option.some_injective _ (h₁.symm.trans h₁')
    rw [tensor_f_of_le (not_lt.1 (mt hcond.1 hx)), ψ₂.f_of_apply_eq_some hz h₂ h₂',
      Option.map_some]

/-- The **tensor product** `ψ₁ ⊗ ψ₂` of two morphisms: it sends `b₁ ⊗ b₂` to `ψ₁ b₁ ⊗ ψ₂ b₂`,
which is `0` as soon as one of `ψ₁ b₁`, `ψ₂ b₂` is. -/
def tensor (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) : Hom (c₁.tensor c₂) (d₁.tensor d₂) where
  toFun x := Option.map₂ Prod.mk (ψ₁ x.1) (ψ₂ x.2)
  wt_of_toFun_eq_some {x y} h := by
    obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := Option.map₂_eq_some_iff.1 h
    simp [ψ₁.wt_of_apply_eq_some h₁, ψ₂.wt_of_apply_eq_some h₂]
  ε_of_toFun_eq_some {i x y} h := by
    obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := Option.map₂_eq_some_iff.1 h
    simp [ψ₁.ε_of_apply_eq_some h₁, ψ₂.ε_of_apply_eq_some h₂, ψ₁.wt_of_apply_eq_some h₁]
  f_of_toFun_eq_some hf h h' := tensor_f_of_map₂_eq_some ψ₁ ψ₂ hf h h'

theorem tensor_apply (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) (x : B₁ × B₂) :
    ψ₁.tensor ψ₂ x = Option.map₂ Prod.mk (ψ₁ x.1) (ψ₂ x.2) := (rfl)

@[simp]
theorem tensor_apply_eq_some_iff (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) {x : B₁ × B₂}
    {y : B₃ × B₄} : ψ₁.tensor ψ₂ x = some y ↔ ψ₁ x.1 = some y.1 ∧ ψ₂ x.2 = some y.2 := by
  simp [tensor_apply, Prod.ext_iff]

@[simp]
theorem tensor_apply_eq_none_iff (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) {x : B₁ × B₂} :
    ψ₁.tensor ψ₂ x = none ↔ ψ₁ x.1 = none ∨ ψ₂ x.2 = none := by
  simp [tensor_apply]

@[simp]
theorem tensor_id : (Hom.id c₁).tensor (Hom.id c₂) = Hom.id (c₁.tensor c₂) :=
  ext fun x => by simp

theorem tensor_comp (χ₁ : Hom d₁ e₁) (χ₂ : Hom d₂ e₂) (ψ₁ : Hom c₁ d₁) (ψ₂ : Hom c₂ d₂) :
    (χ₁.comp ψ₁).tensor (χ₂.comp ψ₂) = (χ₁.tensor χ₂).comp (ψ₁.tensor ψ₂) := by
  ext x : 1
  simp only [tensor_apply, comp_apply]
  cases ψ₁ x.1 <;> cases ψ₂ x.2 <;> simp

variable {ψ₁ : Hom c₁ d₁} {ψ₂ : Hom c₂ d₂}

/-- The tensor product of morphisms, applied to an element moved by an operator on the left
factor. -/
private lemma tensor_bind_map_left (o : Option B₁) (x₂ : B₂) :
    (o.map (·, x₂)).bind (ψ₁.tensor ψ₂) = Option.map₂ Prod.mk (o.bind ψ₁) (ψ₂ x₂) := by
  cases o <;> simp [tensor_apply]

/-- The tensor product of morphisms, applied to an element moved by an operator on the right
factor. -/
private lemma tensor_bind_map_right (x₁ : B₁) (o : Option B₂) :
    (o.map (x₁, ·)).bind (ψ₁.tensor ψ₂) = Option.map₂ Prod.mk (ψ₁ x₁) (o.bind ψ₂) := by
  cases o <;> simp [tensor_apply]

/-- **The tensor product of strict morphisms is strict.** -/
theorem IsStrict.tensor (h₁ : ψ₁.IsStrict) (h₂ : ψ₂.IsStrict) : (ψ₁.tensor ψ₂).IsStrict where
  map_e i x := by
    obtain ⟨x₁, x₂⟩ := x
    rw [tensor_apply]
    by_cases hx : c₂.ε i x₂ ≤ c₁.φ i x₁
    · rw [tensor_e_of_le hx, tensor_bind_map_left, h₁.map_e]
      rcases hy₁ : ψ₁ x₁ with _ | y₁
      · simp
      rcases hy₂ : ψ₂ x₂ with _ | y₂
      · simp
      simp only [Option.bind_some, Option.map₂_coe_right, Option.map_some]
      rw [tensor_e_of_le (by rwa [ψ₁.φ_of_apply_eq_some hy₁, ψ₂.ε_of_apply_eq_some hy₂])]
    · rw [tensor_e_of_lt (not_le.1 hx), tensor_bind_map_right, h₂.map_e]
      rcases hy₁ : ψ₁ x₁ with _ | y₁
      · simp
      rcases hy₂ : ψ₂ x₂ with _ | y₂
      · simp
      simp only [Option.bind_some, Option.map₂_coe_left, Option.map₂_coe_right, Option.map_some]
      rw [tensor_e_of_lt (by rwa [ψ₁.φ_of_apply_eq_some hy₁, ψ₂.ε_of_apply_eq_some hy₂,
        ← not_le])]
  map_f i x := by
    obtain ⟨x₁, x₂⟩ := x
    rw [tensor_apply]
    by_cases hx : c₂.ε i x₂ < c₁.φ i x₁
    · rw [tensor_f_of_lt hx, tensor_bind_map_left, h₁.map_f]
      rcases hy₁ : ψ₁ x₁ with _ | y₁
      · simp
      rcases hy₂ : ψ₂ x₂ with _ | y₂
      · simp
      simp only [Option.bind_some, Option.map₂_coe_right, Option.map_some]
      rw [tensor_f_of_lt (by rwa [ψ₁.φ_of_apply_eq_some hy₁, ψ₂.ε_of_apply_eq_some hy₂])]
    · rw [tensor_f_of_le (not_lt.1 hx), tensor_bind_map_right, h₂.map_f]
      rcases hy₁ : ψ₁ x₁ with _ | y₁
      · simp
      rcases hy₂ : ψ₂ x₂ with _ | y₂
      · simp
      simp only [Option.bind_some, Option.map₂_coe_left, Option.map₂_coe_right, Option.map_some]
      rw [tensor_f_of_le (by rwa [ψ₁.φ_of_apply_eq_some hy₁, ψ₂.ε_of_apply_eq_some hy₂,
        ← not_lt])]

/-- **The tensor product of embeddings is an embedding.** -/
theorem IsEmbedding.tensor (h₁ : ψ₁.IsEmbedding) (h₂ : ψ₂.IsEmbedding) :
    (ψ₁.tensor ψ₂).IsEmbedding := by
  rw [isEmbedding_iff] at h₁ h₂ ⊢
  refine ⟨fun x => by simp [h₁.1, h₂.1], fun x x' h => ?_⟩
  obtain ⟨y₁, hy₁⟩ := Option.ne_none_iff_exists'.1 (h₁.1 x.1)
  obtain ⟨y₂, hy₂⟩ := Option.ne_none_iff_exists'.1 (h₂.1 x.2)
  have h' : ψ₁.tensor ψ₂ x' = some (y₁, y₂) := by
    rw [← h, tensor_apply_eq_some_iff]
    exact ⟨hy₁, hy₂⟩
  rw [tensor_apply_eq_some_iff] at h'
  exact Prod.ext (h₁.2 (hy₁.trans h'.1.symm)) (h₂.2 (hy₂.trans h'.2.symm))

end Hom

namespace StrictIso

variable {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂} {d₁ : KashiwaraCrystal D B₃}
  {d₂ : KashiwaraCrystal D B₄}

/-- The **tensor product of two strict isomorphisms** is a strict isomorphism. -/
def tensorCongr (ψ₁ : StrictIso c₁ d₁) (ψ₂ : StrictIso c₂ d₂) :
    StrictIso (c₁.tensor c₂) (d₁.tensor d₂) where
  toEquiv := ψ₁.toEquiv.prodCongr ψ₂.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodCongr_apply, Prod.map, coe_toEquiv, tensor_e,
      φ_apply, ε_apply]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

@[simp]
theorem tensorCongr_apply (ψ₁ : StrictIso c₁ d₁) (ψ₂ : StrictIso c₂ d₂) (x : B₁ × B₂) :
    ψ₁.tensorCongr ψ₂ x = (ψ₁ x.1, ψ₂ x.2) := (rfl)

variable (c₁ c₂) (c₃ : KashiwaraCrystal D B₃)

/-- The **associator** `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)`, `(b₁ ⊗ b₂) ⊗ b₃ ↦ b₁ ⊗ (b₂ ⊗ b₃)`. -/
def tensorAssoc : StrictIso ((c₁.tensor c₂).tensor c₃) (c₁.tensor (c₂.tensor c₃)) :=
  (ofEq (tensor_assoc c₁ c₂ c₃)).trans
    (transportIso (c₁.tensor (c₂.tensor c₃)) (Equiv.prodAssoc B₁ B₂ B₃).symm).symm

@[simp]
theorem tensorAssoc_apply (x : (B₁ × B₂) × B₃) :
    tensorAssoc c₁ c₂ c₃ x = Equiv.prodAssoc B₁ B₂ B₃ x := (rfl)

/-- The **right unitor** `B ⊗ T₀ ≅ B`, `b ⊗ t₀ ↦ b`. -/
def tensorOfWeightZero : StrictIso (c₁.tensor (ofWeight D 0)) c₁ where
  toEquiv := Equiv.prodPUnit B₁
  wt_toFun x := by simp
  ε_toFun i x := (tensor_ofWeight_ε c₁ 0 i x.1 x.2).symm
  e_toFun i x := by
    obtain ⟨x, u⟩ := x
    simp [Option.map_map, Function.comp_def]

@[simp]
theorem tensorOfWeightZero_apply (x : B₁ × Unit) : tensorOfWeightZero c₁ x = x.1 := (rfl)

/-- The **left unitor** `T₀ ⊗ B ≅ B`, `t₀ ⊗ b ↦ b`. -/
def ofWeightZeroTensor : StrictIso ((ofWeight D 0).tensor c₁) c₁ where
  toEquiv := Equiv.punitProd B₁
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by
    obtain ⟨u, x⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.punitProd_apply]
    rcases eq_or_ne (c₁.ε i x) ⊥ with h | h
    · rw [tensor_e_of_le (by simp [h]), c₁.e_eq_none_of_ε_eq_bot h]
      simp
    · rw [tensor_e_of_lt (by simpa [bot_lt_iff_ne_bot] using h)]
      simp [Option.map_map, Function.comp_def]

@[simp]
theorem ofWeightZeroTensor_apply (x : Unit × B₁) : ofWeightZeroTensor c₁ x = x.2 := (rfl)

variable (D) in
/-- **`T_λ ⊗ T_μ ≅ T_(λ+μ)`**. -/
def ofWeightTensorOfWeight (μ ν : X) :
    StrictIso ((ofWeight D μ).tensor (ofWeight D ν)) (ofWeight D (μ + ν)) where
  toEquiv := Equiv.prodPUnit Unit
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp [tensor_e]

end StrictIso

end KashiwaraCrystal

end TauCeti
