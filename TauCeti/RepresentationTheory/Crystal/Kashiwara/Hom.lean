/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# Morphisms, embeddings, and isomorphisms of Kashiwara crystals

This file develops morphisms and isomorphisms of Kashiwara crystals over a Cartan datum `D`
(Kashiwara, Banff §7.2, §7.6):

* `TauCeti.KashiwaraCrystal.Hom`: morphisms `B ∪ {0} → B' ∪ {0}` sending `0` to `0`, preserving
  `wt`, `ε`, and `φ` at defined values, and commuting with defined `e` and `f` transitions;
* `TauCeti.KashiwaraCrystal.Hom.IsStrict`: strict morphisms commuting everywhere on `B ∪ {0}` with
  both `e i` and `f i`, hence with iterated root operators `eIter` and `fIter`;
* `TauCeti.KashiwaraCrystal.Hom.IsEmbedding`: injective morphisms on `B ∪ {0}`;
* `TauCeti.KashiwaraCrystal.Iso`: crystal isomorphisms, including `transportIso`,
  `Iso.ofBijective` (bijective strict morphisms are isomorphisms), and `Iso.ofBijectiveOfMapE`
  (bijective maps between seminormal crystals preserving `wt` and commuting with `e` are
  isomorphisms).

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, (7.6)–(7.9), and §7.6.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

universe u v w x₁ x₂ x₃

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} {B : Type x₁} {B' : Type x₂} {B'' : Type x₃}

/-! ### Morphisms, strict morphisms, embeddings, and isomorphisms -/

/-- A **morphism** of Kashiwara crystals `B ∪ {0} → B' ∪ {0}` sending `0` to `0` (Banff §7.2,
(7.6)–(7.9)): a map `B → Option B'` preserving weights and `ε` (hence `φ`) at defined values, and
commuting with defined raising (hence lowering) transitions. -/
structure Hom (c : KashiwaraCrystal D B) (d : KashiwaraCrystal D B') where
  /-- The underlying map `B → Option B'`, with `none` representing `0`. -/
  toFun : B → Option B'
  /-- Defined values preserve weights. -/
  wt_of_eq_some {x : B} {y : B'} : toFun x = some y → d.wt y = c.wt x
  /-- Defined values preserve `ε i`. -/
  ε_of_eq_some (i : ι) {x : B} {y : B'} : toFun x = some y → d.ε i y = c.ε i x
  /-- Defined raising transitions commute with the morphism. -/
  e_of_eq_some (i : ι) {x x' : B} {y y' : B'} :
    toFun x = some y → c.e i x = some x' → toFun x' = some y' → d.e i y = some y'

namespace Hom

variable {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {d' : KashiwaraCrystal D B''}

instance : FunLike (Hom c d) B (Option B') where
  coe := toFun
  coe_injective ψ χ hfun := by cases ψ; cases χ; congr

@[simp]
theorem toFun_eq_coe (ψ : Hom c d) : ψ.toFun = ψ := (rfl)

@[simp]
theorem coe_mk (g : B → Option B') (hwt hε he) : ⇑(⟨g, hwt, hε, he⟩ : Hom c d) = g := (rfl)

@[ext]
theorem ext {ψ χ : Hom c d} (hfun : ∀ x, ψ x = χ x) : ψ = χ :=
  DFunLike.ext _ _ hfun

variable (ψ : Hom c d) (i : ι)

/-- Defined values preserve `φ i`. -/
theorem φ_of_eq_some {x : B} {y : B'} (hxy : ψ x = some y) : d.φ i y = c.φ i x := by
  rw [d.φ_eq_ε_add, c.φ_eq_ε_add, ψ.wt_of_eq_some hxy, ψ.ε_of_eq_some i hxy]

/-- Defined lowering transitions commute with a morphism. -/
theorem f_of_eq_some {x x' : B} {y y' : B'} (hxy : ψ x = some y) (hf : c.f i x = some x')
    (hxy' : ψ x' = some y') : d.f i y = some y' :=
  d.f_eq_some_iff.mpr (ψ.e_of_eq_some i hxy' (c.f_eq_some_iff.mp hf) hxy)

variable (c) in
/-- The identity crystal morphism. -/
def id : Hom c c where
  toFun x := some x
  wt_of_eq_some := fun hxy => by cases hxy; rfl
  ε_of_eq_some _ := fun hxy => by cases hxy; rfl
  e_of_eq_some _ := fun h1 h2 h3 => by cases h1; cases h3; exact h2

@[simp]
theorem id_apply (x : B) : Hom.id c x = some x := (rfl)

/-- Composition of crystal morphisms, via `Option.bind`. -/
def comp (χ : Hom d d') (ψ : Hom c d) : Hom c d' where
  toFun x := (ψ x).bind χ
  wt_of_eq_some := fun hxy => by
    rw [Option.bind_eq_some_iff] at hxy
    obtain ⟨z, hz, hzy⟩ := hxy
    rw [χ.wt_of_eq_some hzy, ψ.wt_of_eq_some hz]
  ε_of_eq_some i := fun hxy => by
    rw [Option.bind_eq_some_iff] at hxy
    obtain ⟨z, hz, hzy⟩ := hxy
    rw [χ.ε_of_eq_some i hzy, ψ.ε_of_eq_some i hz]
  e_of_eq_some i := fun h1 h2 h3 => by
    rw [Option.bind_eq_some_iff] at h1 h3
    obtain ⟨z, hz, hzy⟩ := h1
    obtain ⟨z', hz', hzy'⟩ := h3
    exact χ.e_of_eq_some i hzy (ψ.e_of_eq_some i hz h2 hz') hzy'

@[simp]
theorem comp_apply (χ : Hom d d') (ψ : Hom c d) (x : B) : χ.comp ψ x = (ψ x).bind χ := (rfl)

@[simp]
theorem comp_id : ψ.comp (Hom.id c) = ψ :=
  ext fun _ => by simp

@[simp]
theorem id_comp : (Hom.id d).comp ψ = ψ :=
  ext fun _ => by simp

theorem comp_assoc {B''' : Type*} {d'' : KashiwaraCrystal D B'''} (θ : Hom d' d'')
    (χ : Hom d d') : (θ.comp χ).comp ψ = θ.comp (χ.comp ψ) :=
  ext fun _ => by simp [Option.bind_assoc]

/-- A morphism of crystals is also a morphism between the reversed crystals. -/
def dual : Hom c.dual d.dual where
  toFun := ψ
  wt_of_eq_some := fun hxy => by simp [ψ.wt_of_eq_some hxy]
  ε_of_eq_some i := fun hxy => by simpa using ψ.φ_of_eq_some i hxy
  e_of_eq_some i := fun h1 h2 h3 => by simpa using ψ.f_of_eq_some i h1 (by simpa using h2) h3

@[simp]
theorem dual_apply (x : B) : ψ.dual x = ψ x := (rfl)

/-- A morphism `ψ : Hom c d` is **strict** (Banff §7.2) when it commutes with both `e i` and
`f i` everywhere on `B ∪ {0}`: `(ψ x).bind (d.e i) = (c.e i x).bind ψ` and similarly for `f i`. -/
structure IsStrict (ψ : Hom c d) : Prop where
  /-- Commutation with `e i` on `B ∪ {0}`. -/
  e_bind (i : ι) (x : B) : (ψ x).bind (d.e i) = (c.e i x).bind ψ
  /-- Commutation with `f i` on `B ∪ {0}`. -/
  f_bind (i : ι) (x : B) : (ψ x).bind (d.f i) = (c.f i x).bind ψ

theorem isStrict_id (c : KashiwaraCrystal D B) : (Hom.id c).IsStrict :=
  ⟨fun i x => by simp, fun i x => by simp⟩

theorem IsStrict.dual {ψ : Hom c d} (hψ : ψ.IsStrict) : ψ.dual.IsStrict :=
  ⟨fun i x => by simpa using hψ.f_bind i x, fun i x => by simpa using hψ.e_bind i x⟩

private theorem IsStrict.comp_e_bind {ψ : Hom c d} {χ : Hom d d'}
    (hχ : χ.IsStrict) (hψ : ψ.IsStrict) (i : ι) (x : B) :
    ((χ.comp ψ) x).bind (d'.e i) = (c.e i x).bind (χ.comp ψ) := by
  simp only [comp_apply, Option.bind_assoc]
  simp_rw [hχ.e_bind]
  rw [← Option.bind_assoc, hψ.e_bind, Option.bind_assoc]

theorem IsStrict.comp {χ : Hom d d'} (hχ : χ.IsStrict) (hψ : ψ.IsStrict) :
    (χ.comp ψ).IsStrict :=
  ⟨hχ.comp_e_bind hψ, fun i x => by simpa using hχ.dual.comp_e_bind hψ.dual i x⟩

section StrictAndEmbedding

variable {ψ}

theorem IsStrict.eIter_bind (hψ : ψ.IsStrict) (i : ι) (n : ℕ) (x : B) :
    (ψ x).bind (d.eIter i n) = (c.eIter i n x).bind ψ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [eIter_succ, ← Option.bind_assoc, hψ.e_bind]
    rw [Option.bind_assoc, Option.bind_assoc]
    congr 1
    funext z
    exact ih z

theorem IsStrict.fIter_bind (hψ : ψ.IsStrict) (i : ι) (n : ℕ) (x : B) :
    (ψ x).bind (d.fIter i n) = (c.fIter i n x).bind ψ := by
  simpa using hψ.dual.eIter_bind i n x

/-- If a strict morphism sends `x` to `none` and `c.e i x = some z`, then it also sends `z` to
`none`. -/
theorem IsStrict.eq_none_of_e_eq_some {i : ι} {x z : B} (hψ : ψ.IsStrict)
    (hx : ψ x = none) (he : c.e i x = some z) : ψ z = none := by
  simpa [hx, he] using (hψ.e_bind i x).symm

/-- If a strict morphism sends `x` to `none` and `c.f i x = some z`, then it also sends `z` to
`none`. -/
theorem IsStrict.eq_none_of_f_eq_some {i : ι} {x z : B} (hψ : ψ.IsStrict)
    (hx : ψ x = none) (hf : c.f i x = some z) : ψ z = none := by
  simpa [hx, hf] using (hψ.f_bind i x).symm

/-- A morphism `ψ : Hom c d` is an **embedding** (Banff §7.2) when the induced map
`B ∪ {0} → B' ∪ {0}` is injective, equivalently `∀ x, ψ x ≠ none` and `Function.Injective ψ`. -/
def IsEmbedding (ψ : Hom c d) : Prop :=
  Function.Injective (fun o : Option B => o.bind ψ)

/-- A crystal morphism is an embedding if and only if its extension to `Option` is injective. -/
theorem isEmbedding_def (ψ : Hom c d) :
    ψ.IsEmbedding ↔ Function.Injective (fun o : Option B => o.bind ψ) :=
  Iff.rfl

theorem isEmbedding_iff (ψ : Hom c d) :
    ψ.IsEmbedding ↔ (∀ x, ψ x ≠ none) ∧ Function.Injective ψ := by
  rw [isEmbedding_def]
  constructor
  · intro hinj
    refine ⟨fun x hx => ?_, fun x₁ x₂ eq => ?_⟩
    · have h0 : (some x).bind ψ = none.bind ψ := by simpa using hx
      exact Option.some_ne_none x (hinj h0)
    · exact Option.some.inj (hinj (by simpa using eq))
  · rintro ⟨hne, hinj⟩ o₁ o₂ ho
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some x₂ => exact (hne x₂ (by simpa using ho.symm)).elim
    | some x₁ =>
      cases o₂ with
      | none => exact (hne x₁ (by simpa using ho)).elim
      | some x₂ => exact congrArg some (hinj (by simpa using ho))

theorem isEmbedding_id (c : KashiwaraCrystal D B) : (Hom.id c).IsEmbedding :=
  (isEmbedding_iff _).mpr ⟨fun _ => Option.some_ne_none _, fun _ _ eq => Option.some.inj eq⟩

theorem IsEmbedding.comp {χ : Hom d d'} (hχ : χ.IsEmbedding) (hψ : ψ.IsEmbedding) :
    (χ.comp ψ).IsEmbedding :=
  (isEmbedding_def _).mpr fun o₁ o₂ ho =>
    (isEmbedding_def ψ).mp hψ ((isEmbedding_def χ).mp hχ (by simpa [Option.bind_assoc] using ho))

theorem IsEmbedding.dual (hψ : ψ.IsEmbedding) : ψ.dual.IsEmbedding := by
  rw [isEmbedding_iff]
  simpa only [dual_apply, Function.Injective] using (isEmbedding_iff ψ).mp hψ

end StrictAndEmbedding

section TotalMap

/-- Unwrap a total crystal morphism `ψ` (one with `∀ x, (ψ x).isSome`) as a function `B → B'`. -/
def totalMap (ψ : Hom c d) (hψ : ∀ x, (ψ x).isSome) (x : B) : B' :=
  (ψ x).get (hψ x)

@[simp]
theorem some_totalMap (ψ : Hom c d) (hψ : ∀ x, (ψ x).isSome) (x : B) :
    some (ψ.totalMap hψ x) = ψ x :=
  Option.some_get (hψ x)

/-- Every crystal embedding is defined everywhere on `B`. -/
theorem IsEmbedding.isSome {ψ : Hom c d} (hψ : ψ.IsEmbedding) (x : B) : (ψ x).isSome :=
  Option.isSome_iff_ne_none.mpr (((isEmbedding_iff ψ).mp hψ).1 x)

/-- A morphism whose `Option`-extension is injective is defined everywhere on `B`. -/
theorem isSome_of_injective (ψ : Hom c d)
    (hinj : Function.Injective (fun o : Option B => o.bind ψ)) (x : B) : (ψ x).isSome :=
  IsEmbedding.isSome ((isEmbedding_def ψ).mpr hinj) x

/-- A total crystal morphism preserves weights via `totalMap`. -/
theorem wt_totalMap (ψ : Hom c d) (hψ : ∀ x, (ψ x).isSome) (x : B) :
    d.wt (ψ.totalMap hψ x) = c.wt x :=
  ψ.wt_of_eq_some (ψ.some_totalMap hψ x).symm

/-- A total crystal morphism preserves `ε i` via `totalMap`. -/
theorem ε_totalMap (ψ : Hom c d) (hψ : ∀ x, (ψ x).isSome) (i : ι) (x : B) :
    d.ε i (ψ.totalMap hψ x) = c.ε i x :=
  ψ.ε_of_eq_some i (ψ.some_totalMap hψ x).symm

/-- A total strict crystal morphism commutes with `e i` via `totalMap`. -/
theorem IsStrict.e_totalMap {ψ : Hom c d} (hstrict : ψ.IsStrict) (hψ : ∀ x, (ψ x).isSome)
    (i : ι) (x : B) : d.e i (ψ.totalMap hψ x) = (c.e i x).map (ψ.totalMap hψ) := by
  have h1 := hstrict.e_bind i x
  rw [← ψ.some_totalMap hψ x, Option.bind_some] at h1
  rw [h1]
  cases c.e i x with
  | none => rfl
  | some x' => rw [Option.bind_some, ← ψ.some_totalMap hψ x', Option.map_some]

/-- A morphism whose `Option`-extension is bijective has a bijective `totalMap`. -/
theorem bijective_totalMap (ψ : Hom c d)
    (hbij : Function.Bijective (fun o : Option B => o.bind ψ)) :
    Function.Bijective (ψ.totalMap (ψ.isSome_of_injective hbij.injective)) := by
  have hψ := ψ.isSome_of_injective hbij.injective
  refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
  · exact Option.some.inj (hbij.injective (by
      simpa only [Option.bind_some, ← ψ.some_totalMap hψ] using congrArg some hx))
  · obtain ⟨o, ho⟩ := hbij.surjective (some y)
    cases o with
    | none => simp at ho
    | some x => exact ⟨x, Option.some.inj ((ψ.some_totalMap hψ x).trans ho)⟩

end TotalMap

end Hom

/-- An **isomorphism** of Kashiwara crystals (Banff §7.2): a bijection `B ≃ B'` preserving `wt`
and `ε` (hence `φ`) and commuting with `e` (hence `f`). -/
structure Iso (c : KashiwaraCrystal D B) (d : KashiwaraCrystal D B') extends B ≃ B' where
  /-- An isomorphism preserves weights. -/
  wt_toFun (x : B) : d.wt (toFun x) = c.wt x
  /-- An isomorphism preserves `ε i`. -/
  ε_toFun (i : ι) (x : B) : d.ε i (toFun x) = c.ε i x
  /-- An isomorphism commutes with the raising operators. -/
  e_toFun (i : ι) (x : B) : d.e i (toFun x) = (c.e i x).map toFun

namespace Iso

variable {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {d' : KashiwaraCrystal D B''}

instance : EquivLike (Iso c d) B B' where
  coe ψ := ψ.toFun
  inv ψ := ψ.invFun
  left_inv ψ := ψ.left_inv
  right_inv ψ := ψ.right_inv
  coe_injective' ψ χ eq _ := by
    obtain ⟨ψ, _, _, _⟩ := ψ
    obtain ⟨χ, _, _, _⟩ := χ
    congr
    exact Equiv.coe_fn_injective eq

@[simp]
theorem coe_toEquiv (ψ : Iso c d) : ⇑ψ.toEquiv = ψ := (rfl)

@[simp]
theorem coe_mk (g : B ≃ B') (hwt hε he) : ⇑(⟨g, hwt, hε, he⟩ : Iso c d) = g := (rfl)

@[ext]
theorem ext {ψ χ : Iso c d} (eq : ∀ x, ψ x = χ x) : ψ = χ :=
  DFunLike.ext _ _ eq

variable (ψ : Iso c d) (i : ι) (x : B)

@[simp]
theorem wt_apply : d.wt (ψ x) = c.wt x := ψ.wt_toFun x

@[simp]
theorem ε_apply : d.ε i (ψ x) = c.ε i x := ψ.ε_toFun i x

@[simp]
theorem e_apply : d.e i (ψ x) = (c.e i x).map ψ := ψ.e_toFun i x

@[simp]
theorem φ_apply : d.φ i (ψ x) = c.φ i x := by
  rw [d.φ_eq_ε_add, c.φ_eq_ε_add, ψ.wt_apply, ψ.ε_apply]

@[simp]
theorem f_apply : d.f i (ψ x) = (c.f i x).map ψ := by
  cases hf : c.f i x with
  | none =>
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hmem := d.f_eq_some_iff.mp hy
    obtain ⟨x', hx'⟩ : ∃ x', ψ x' = y := ψ.toEquiv.surjective y
    subst hx'
    have he : d.e i (ψ x') = some (ψ x) := hmem
    rw [ψ.e_apply] at he
    obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.mp he
    have := ψ.toEquiv.injective hzx
    subst this
    rw [c.f_eq_some_iff.mpr hz] at hf
    exact Option.some_ne_none _ hf
  | some x' =>
    rw [Option.map_some, d.f_eq_some_iff, ψ.e_apply, c.f_eq_some_iff.mp hf, Option.map_some]

/-- An isomorphism of crystals is also an isomorphism of the reversed crystals. -/
def dual : Iso c.dual d.dual where
  toEquiv := ψ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp

@[simp]
theorem dual_apply : ψ.dual x = ψ x := (rfl)

@[simp]
theorem eIter_apply (n : ℕ) : d.eIter i n (ψ x) = (c.eIter i n x).map ψ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [eIter_succ, eIter_succ, e_apply]
    cases c.e i x <;> simp [ih]

@[simp]
theorem fIter_apply (n : ℕ) : d.fIter i n (ψ x) = (c.fIter i n x).map ψ := by
  have h := ψ.dual.eIter_apply i x n
  simpa [Option.map_eq_bind] using h

/-- View an isomorphism as a crystal morphism. -/
def toHom : Hom c d where
  toFun x := some (ψ x)
  wt_of_eq_some := fun hxy => by cases hxy; exact ψ.wt_apply _
  ε_of_eq_some i := fun hxy => by cases hxy; exact ψ.ε_apply i _
  e_of_eq_some i := fun h1 h2 h3 => by
    cases h1; cases h3
    rw [ψ.e_apply, h2, Option.map_some]

@[simp]
theorem toHom_apply : ψ.toHom x = some (ψ x) := (rfl)

theorem toHom_isStrict : ψ.toHom.IsStrict :=
  ⟨fun i x => by simp [Option.map_eq_bind], fun i x => by simp [Option.map_eq_bind]⟩

theorem toHom_isEmbedding : ψ.toHom.IsEmbedding :=
  (Hom.isEmbedding_iff _).mpr ⟨fun _ => Option.some_ne_none _,
    fun _ _ eq => ψ.toEquiv.injective (Option.some.inj eq)⟩

@[simp]
theorem dual_toHom : ψ.dual.toHom = ψ.toHom.dual :=
  Hom.ext fun _ => rfl

variable (c) in
/-- The identity crystal isomorphism. -/
def refl : Iso c c where
  toEquiv := Equiv.refl B
  wt_toFun _ := rfl
  ε_toFun _ _ := rfl
  e_toFun _ x := by simp

@[simp]
theorem refl_apply : Iso.refl c x = x := (rfl)

@[simp]
theorem refl_toHom : (Iso.refl c).toHom = Hom.id c :=
  Hom.ext fun _ => rfl

private theorem symm_toEquiv_apply (ψ : Iso c d) (x : B) :
    ψ.toEquiv.symm (ψ x) = x :=
  ψ.toEquiv.symm_apply_apply x

/-- The inverse of a crystal isomorphism. -/
def symm : Iso d c where
  toEquiv := ψ.toEquiv.symm
  wt_toFun y := by obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y; simp [symm_toEquiv_apply]
  ε_toFun i y := by obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y; simp [symm_toEquiv_apply]
  e_toFun i y := by
    obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
    simp [symm_toEquiv_apply, Option.map_map, Function.comp_def]

@[simp]
theorem toEquiv_symm : ψ.symm.toEquiv = ψ.toEquiv.symm := (rfl)

@[simp]
theorem coe_toEquiv_symm : ⇑ψ.toEquiv.symm = ψ.symm := (rfl)

theorem symm_apply (y : B') : ψ.symm y = ψ.toEquiv.symm y := (rfl)

@[simp]
theorem symm_apply_apply : ψ.symm (ψ x) = x := ψ.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (y : B') : ψ (ψ.symm y) = y := ψ.toEquiv.apply_symm_apply y

@[simp]
theorem symm_symm : ψ.symm.symm = ψ := (rfl)

/-- Composition of crystal isomorphisms. -/
def trans (χ : Iso d d') : Iso c d' where
  toEquiv := ψ.toEquiv.trans χ.toEquiv
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun _ _ := by simp [Option.map_map, Function.comp_def]

@[simp]
theorem trans_apply (χ : Iso d d') : ψ.trans χ x = χ (ψ x) := (rfl)

@[simp]
theorem trans_toHom (χ : Iso d d') : (ψ.trans χ).toHom = χ.toHom.comp ψ.toHom :=
  Hom.ext fun _ => rfl

@[simp]
theorem self_trans_symm : ψ.trans ψ.symm = Iso.refl c := ext fun _ => by simp

@[simp]
theorem symm_trans_self : ψ.symm.trans ψ = Iso.refl d := ext fun _ => by simp

end Iso

/-- The crystal isomorphism from `c` to its transport along a bijection `σ : B ≃ B'`. -/
def transportIso (c : KashiwaraCrystal D B) (σ : B ≃ B') : Iso c (c.transport σ) where
  toEquiv := σ
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by simp

@[simp]
theorem transportIso_apply (c : KashiwaraCrystal D B) (σ : B ≃ B') (x : B) :
    c.transportIso σ x = σ x := (rfl)

@[simp]
theorem transportIso_symm_apply (c : KashiwaraCrystal D B) (σ : B ≃ B') (y : B') :
    (c.transportIso σ).symm y = σ.symm y := (rfl)

/-- A strict morphism of Kashiwara crystals that is bijective on `B ∪ {0}` is an isomorphism. -/
noncomputable def Iso.ofBijective {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (ψ : Hom c d) (hstrict : ψ.IsStrict)
    (hbij : Function.Bijective (fun o : Option B => o.bind ψ)) : Iso c d where
  toEquiv := Equiv.ofBijective
    (ψ.totalMap (ψ.isSome_of_injective hbij.injective))
    (ψ.bijective_totalMap hbij)
  wt_toFun := ψ.wt_totalMap _
  ε_toFun := ψ.ε_totalMap _
  e_toFun := hstrict.e_totalMap _

theorem Iso.ofBijective_toEquiv {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (ψ : Hom c d) (hstrict : ψ.IsStrict)
    (hbij : Function.Bijective (fun o : Option B => o.bind ψ)) :
    (Iso.ofBijective ψ hstrict hbij).toEquiv =
      Equiv.ofBijective
        (ψ.totalMap (ψ.isSome_of_injective hbij.injective))
        (ψ.bijective_totalMap hbij) :=
  (rfl)

@[simp]
theorem Iso.ofBijective_apply {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (ψ : Hom c d) (hstrict : ψ.IsStrict)
    (hbij : Function.Bijective (fun o : Option B => o.bind ψ)) (x : B) :
    some (Iso.ofBijective ψ hstrict hbij x) = ψ x := by
  rw [← Iso.coe_toEquiv, Iso.ofBijective_toEquiv, Equiv.ofBijective_apply, Hom.some_totalMap]

@[simp]
theorem Iso.ofBijective_toHom {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (ψ : Hom c d) (hstrict : ψ.IsStrict)
    (hbij : Function.Bijective (fun o : Option B => o.bind ψ)) :
    (Iso.ofBijective ψ hstrict hbij).toHom = ψ :=
  Hom.ext fun x => by simp

/-! ### Seminormal morphism criteria -/

namespace IsSeminormal

variable {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}

/-- A map between seminormal crystals commuting with `e i` preserves `ε i`. -/
theorem ε_apply_eq_of_e_map (hc : c.IsSeminormal) (hd : d.IsSeminormal) {i : ι} {g : B → B'}
    (hg : ∀ x, d.e i (g x) = (c.e i x).map g) (x : B) : d.ε i (g x) = c.ε i x := by
  obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
  induction n generalizing x with
  | zero =>
    have he : c.e i x = none := (hc.ε_eq_zero_iff i x).mp (by simpa using hn)
    have hd0 : d.ε i (g x) = 0 := (hd.ε_eq_zero_iff i (g x)).mpr (by rw [hg, he, Option.map_none])
    rw [hn, Nat.cast_zero, WithBot.coe_zero, hd0]
  | succ n ih =>
    have hsome : (c.e i x).isSome := by
      rw [← c.eIter_one, hc.isSome_eIter_iff, hn]
      norm_cast
      omega
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hdy : d.e i (g x) = some (g y) := by rw [hg, hy, Option.map_some]
    have hcy : c.ε i y = (n : ℤ) := by
      have hε : c.ε i y + 1 = ((n : ℤ) : WithBot ℤ) + 1 := by
        rw [c.ε_of_e_eq_some hy, hn]
        norm_cast
      exact (WithBot.add_right_inj WithBot.one_ne_bot).mp hε
    rw [← d.ε_of_e_eq_some hdy, ih y hcy, hn, hcy]
    norm_cast

/-- A map between seminormal crystals preserving weights and commuting with `e i` preserves
`φ i`. -/
theorem φ_apply_eq_of_e_map (hc : c.IsSeminormal) (hd : d.IsSeminormal) {i : ι} {g : B → B'}
    (x : B) (hwt : d.wt (g x) = c.wt x) (hg : ∀ x, d.e i (g x) = (c.e i x).map g) :
    d.φ i (g x) = c.φ i x := by
  rw [d.φ_eq_ε_add, c.φ_eq_ε_add, hwt, hc.ε_apply_eq_of_e_map hd hg x]

/-- A map between seminormal crystals preserving weights and commuting with `e i` commutes with
`f i`. -/
theorem f_apply_eq_of_e_map (hc : c.IsSeminormal) (hd : d.IsSeminormal) {i : ι} {g : B → B'}
    (x : B) (hwt : d.wt (g x) = c.wt x) (hg : ∀ x, d.e i (g x) = (c.e i x).map g) :
    d.f i (g x) = (c.f i x).map g := by
  cases hf : c.f i x with
  | none =>
    rw [Option.map_none, ← hd.φ_eq_zero_iff, hc.φ_apply_eq_of_e_map hd x hwt hg,
      hc.φ_eq_zero_iff, hf]
  | some y =>
    rw [Option.map_some, d.f_eq_some_iff, hg, c.f_eq_some_iff.mp hf, Option.map_some]

/-- A total map between seminormal crystals preserving weights and commuting with `e` defines a
crystal morphism (which is strict by `homOfMapE_isStrict`). -/
def homOfMapE (hc : c.IsSeminormal) (hd : d.IsSeminormal) (g : B → B')
    (hwt : ∀ x, d.wt (g x) = c.wt x) (hg : ∀ i x, d.e i (g x) = (c.e i x).map g) :
    Hom c d where
  toFun x := some (g x)
  wt_of_eq_some := fun hxy => by cases hxy; exact hwt _
  ε_of_eq_some i := fun hxy => by cases hxy; exact hc.ε_apply_eq_of_e_map hd (hg i) _
  e_of_eq_some i := fun h1 h2 h3 => by
    cases h1; cases h3
    rw [hg, h2, Option.map_some]

@[simp]
theorem homOfMapE_apply (hc : c.IsSeminormal) (hd : d.IsSeminormal) (g : B → B')
    (hwt : ∀ x, d.wt (g x) = c.wt x) (hg : ∀ i x, d.e i (g x) = (c.e i x).map g) (x : B) :
    homOfMapE hc hd g hwt hg x = some (g x) := (rfl)

/-- The crystal morphism `homOfMapE` constructed from a weight- and `e`-preserving map between
seminormal crystals is strict. -/
theorem homOfMapE_isStrict (hc : c.IsSeminormal) (hd : d.IsSeminormal) (g : B → B')
    (hwt : ∀ x, d.wt (g x) = c.wt x) (hg : ∀ i x, d.e i (g x) = (c.e i x).map g) :
    (homOfMapE hc hd g hwt hg).IsStrict := by
  refine ⟨fun i x => by simp [hg, Option.map_eq_bind], fun i x => ?_⟩
  simp [hc.f_apply_eq_of_e_map hd x (hwt x) (hg i), Option.map_eq_bind]

end IsSeminormal

/-- A bijective map between seminormal crystals preserving weights and commuting with `e` is an
isomorphism. -/
noncomputable def Iso.ofBijectiveOfMapE {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (g : B → B')
    (hbij : Function.Bijective g) (hwt : ∀ x, d.wt (g x) = c.wt x)
    (hg : ∀ i x, d.e i (g x) = (c.e i x).map g) : Iso c d where
  toEquiv := Equiv.ofBijective g hbij
  wt_toFun := hwt
  ε_toFun i x := hc.ε_apply_eq_of_e_map hd (hg i) x
  e_toFun i x := hg i x

@[simp]
theorem Iso.ofBijectiveOfMapE_apply {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (g : B → B')
    (hbij : Function.Bijective g) (hwt : ∀ x, d.wt (g x) = c.wt x)
    (hg : ∀ i x, d.e i (g x) = (c.e i x).map g) (x : B) :
    Iso.ofBijectiveOfMapE hc hd g hbij hwt hg x = g x :=
  Equiv.ofBijective_apply g hbij x

end KashiwaraCrystal

end TauCeti
