/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Collection
public import TauCeti.SetTheory.Forcing.CodedPreorder.Separation

/-!
# Collection and Replacement in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that the extension `M[G]`, the valuations at `G`
of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), satisfies the Collection
principle for every formula of set theory with parameters
(`TauCeti.Forcing.CodedPreorder.exists_forall_exists_mem_realize_extension`), and hence every
instance of the Replacement schema
(`TauCeti.Forcing.CodedPreorder.realize_replacement_extension`). With Separation in the extension
(`TauCeti.Forcing.CodedPreorder.realize_separation_extension`) the image of an element of `M[G]`
under a function defined by a formula over `M[G]` is itself an element of `M[G]`
(`TauCeti.Forcing.CodedPreorder.exists_forall_mem_iff_exists_mem_realize_extension`).

Let `A = σ[G]` for a ground name `σ` coded by `x ∈ M`, and `φ(X, Y)` a formula whose parameters are
assigned ground names. The candidate values are collected in the ground. The relation between a
pair `⟨π, r⟩` of a set `π` and a condition `r`, and a name code `μ ∈ M`, saying that `r` forces
`φ` at the names coded by `π` and `μ`, is definable over `M` by the definability of forcing
(`TauCeti.Forcing.CodedPreorder.definable_forces_sumElim`). By Collection in `M`
(`ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`), applied to the set of the pairs
`⟨π, r⟩` of an entry of a pair of `x` and a condition, some `b ∈ M` contains, for each such pair
that has one, a name code `μ` with `r ⊩ φ(π, μ)`. The pairs `⟨μ, p⟩` of a name code `μ ∈ b` and a
condition `p` code a ground name `ρ`, whose valuation at the nonempty `G` consists of the
valuations of the name codes in `b`.

Its valuation `B = ρ[G]` collects the values of `φ` on `A`. An element `X` of `A` is the valuation
of `π` for some pair `⟨π, q⟩ ∈ x` with `q ∈ G`. If `φ(X, Y)` holds in `M[G]` for some `Y`, the
valuation of a ground name, then by the truth lemma
(`TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`) some `r ∈ G` forces it,
so `b` contains a name code `μ` with `r ⊩ φ(π, μ)`, and by the truth lemma again `φ(X, μ[G])`
holds, with `μ[G] ∈ B`. The value `μ[G]` need not be `Y`, which is why the argument gives
Collection; Replacement, whose formula defines a function on `A`, follows. Neither Choice in `M`
nor a weakest condition is used.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.exists_forall_exists_mem_realize_extension`: the generic
  extension satisfies Collection.
* `TauCeti.Forcing.CodedPreorder.realize_replacement_extension`: the generic extension satisfies
  the Replacement schema.
* `TauCeti.Forcing.CodedPreorder.exists_forall_mem_iff_exists_mem_realize_extension`: the image of
  an element of the generic extension under a function defined over it is an element of it.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4, the proof that `M[G]` satisfies Replacement: an ordinal of `M` bounds the ranks
  of names of the values forced by conditions at the names of the domain, and the names in `M` of
  smaller rank, paired with `1`, name a set containing the range. Here Collection in `M` is
  isolated as a lemma, and every condition is used in place of the weakest condition `1`.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the
  Replacement part of the proof of the Generic Model Theorem (Theorem 14.5).
* Asaf Karagila, *Forcing and Symmetric Extensions*, version of 24 August 2026, Theorem 2.22, the
  Replacement part of its proof.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} (hM : M.IsTransitive) [M ⊨ Theory.zf]
  {α : Type*} [Finite α]
include hM

/-- The truth lemma at a formula with parameters and two further variables, assigned the ground
names `v` and `τ`. -/
private theorem realize_sumElim_toExtension_iff {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.Formula (α ⊕ Fin 2))
    (v : α → P.groundNames) (τ : Fin 2 → P.groundNames) :
    φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
        ![PName.toExtension (G : Set P.Cond) (τ 0), PName.toExtension (G : Set P.Cond) (τ 1)]) ↔
      ∃ p ∈ G, PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 p := by
  have h : PName.toExtension (G : Set P.Cond) ∘ Sum.elim v τ = Sum.elim
      (PName.toExtension (G : Set P.Cond) ∘ v)
      ![PName.toExtension (G : Set P.Cond) (τ 0), PName.toExtension (G : Set P.Cond) (τ 1)] := by
    rw [Sum.comp_elim]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← realize_toExtension_iff_exists_forces hM hG, h, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Over a transitive model `M` of ZF, the relation between a pair `⟨π, r⟩` of a set and a
condition, and a set `μ`, saying that `π` and `μ` are name codes and `r` forces a formula `φ` at
the names they code, its parameters assigned the ground names `v`, is definable over `M`. -/
private theorem definable_exists_eq_pair_forces (φ : Language.set.Formula (α ⊕ Fin 2))
    (v : α → P.groundNames) :
    (Set.univ : Set M).Definable Language.set {w : Fin 2 → M |
      ∃ π, ∃ r : P.Cond, (w 0 : ZFSet.{u}) = pair π r.val ∧ ∃ τ : Fin 2 → P.groundNames,
        (∀ i, P.IsNameCode (![π, (w 1 : ZFSet.{u})] i) ∧
          P.decodeName (![π, (w 1 : ZFSet.{u})] i) = τ i) ∧
          PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 r} := by
  -- The entries of the tuples below are the pair, the code `μ`, the set `π` and the condition `r`.
  have hF : (Set.univ : Set M).Definable Language.set {w : (Fin 2 ⊕ Unit) ⊕ Unit → M |
      ∃ (hc : (w (Sum.inr ()) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : Fin 2 → P.groundNames),
        (∀ i, P.IsNameCode (![(w (Sum.inl (Sum.inr ())) : ZFSet.{u}), w (Sum.inl (Sum.inl 1))] i) ∧
          P.decodeName (![(w (Sum.inl (Sum.inr ())) : ZFSet.{u}), w (Sum.inl (Sum.inl 1))] i) =
            τ i) ∧
          PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨w (Sum.inr ()), hc⟩} := by
    refine (congrArg _ (Set.ext fun w ↦ ?_)).mpr <|
      (definable_forces_sumElim (P := P) hM φ v).preimage_comp
        (fun j : Option (Fin 2) ↦ j.elim (Sum.inr ())
          ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl 1)])
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Option.elim_none,
      Option.elim_some, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Set.Definable.ofPred_exists (L := Language.set) (p := fun (w : Fin 2 → M) (π : M) ↦
    ∃ r : M, (w 0 : ZFSet.{u}) = pair (π : ZFSet.{u}) r ∧
      ∃ (hc : (r : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : Fin 2 → P.groundNames),
        (∀ i, P.IsNameCode (![(π : ZFSet.{u}), w 1] i) ∧
          P.decodeName (![(π : ZFSet.{u}), w 1] i) = τ i) ∧
          PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨r, hc⟩)
    (Set.Definable.ofPred_exists ((hM.definable_eq_pair _ _ _ _).inter hF))
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, r, he, τ, hτ, hF⟩
    have hpM : pair π r.val ∈ M := he ▸ (w 0).prop
    exact ⟨⟨π, hM.mem_of_pair_mem_left hpM⟩, ⟨r.val, r.val_mem hM⟩, he, r.mem_carrier, τ, hτ, hF⟩
  · rintro ⟨π, r, he, hc, τ, hτ, hF⟩
    exact ⟨π, ⟨r, hc⟩, he, τ, hτ, hF⟩

omit [Finite α] in
/-- For an element `b` of `M`, the pairs `⟨μ, p⟩` of a name code `μ ∈ b` and a condition `p` code a
ground name, whose valuation at a nonempty set of conditions contains the valuations of the names
coded in `b`. -/
private theorem exists_mem_groundNames_forall_mem_mk_val {b : ZFSet.{u}} (hbM : b ∈ M) :
    ∃ ρ ∈ P.groundNames, ∀ G : Set P.Cond, G.Nonempty → ∀ μ ∈ b, P.IsNameCode μ →
      ZFSet.mk ((P.decodeName μ).val G) ∈ ZFSet.mk (ρ.val G) := by
  have hyM : prod (b.sep P.IsNameCode) P.carrier ∈ M :=
    hM.prod_mem (hM.sep_mem_of_definable (definable_isNameCode hM) hbM) P.carrier.prop
  have hy : P.IsNameCode (prod (b.sep P.IsNameCode) P.carrier) := by
    refine isNameCode_iff.2 fun z hz ↦ ?_
    obtain ⟨μ, hμ, p, hp, rfl⟩ := mem_prod.1 hz
    exact ⟨μ, p, hp, rfl, (mem_sep.1 hμ).2⟩
  refine ⟨_, decodeName_mem_groundNames hyM hy, fun G ⟨p, hp⟩ μ hμb hμ ↦ ?_⟩
  exact mem_mk_val_decodeName_iff.2
    ⟨μ, p, hp, pair_mem_prod.2 ⟨mem_sep.2 ⟨hμb, hμ⟩, p.mem_carrier⟩, rfl⟩

/-- **Collection in the generic extension.** Let `M` be a transitive model of ZF, `P` a preorder
coded in `M`, and `G` a filter generic over `M`. For a formula `φ(X, Y)` of set theory with
parameters indexed by a finite type, values `w` of the parameters in the extension `M[G]`, and an
element `A` of `M[G]`, some element `B` of `M[G]` contains, for each `X ∈ A` with `φ(X, Y)` for
some `Y` in `M[G]`, an element `Y` with `φ(X, Y)`. -/
theorem exists_forall_exists_mem_realize_extension {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.Formula (α ⊕ Fin 2))
    (w : α → PName.extension P.groundNames G) (A : PName.extension P.groundNames G) :
    ∃ B : PName.extension P.groundNames G, ∀ X : PName.extension P.groundNames G,
      (X : ZFSet.{u}) ∈ (A : ZFSet.{u}) → (∃ Y, φ.Realize (Sum.elim w ![X, Y])) →
        ∃ Y : PName.extension P.groundNames G, (Y : ZFSet.{u}) ∈ (B : ZFSet.{u}) ∧
          φ.Realize (Sum.elim w ![X, Y]) := by
  -- Write the parameters and the set `A` as valuations of ground names.
  obtain ⟨v, rfl⟩ : ∃ v : α → P.groundNames, PName.toExtension (G : Set P.Cond) ∘ v = w :=
    ⟨_, funext fun a ↦ Function.surjInv_eq (PName.toExtension_surjective _) (w a)⟩
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) A
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hσ
  -- Collect in `M` witnesses `μ` of `r ⊩ φ(π, μ)` for the pairs `⟨π, r⟩` of an entry `π` of a
  -- pair of `x` and a condition `r`.
  obtain ⟨b, hbM, hb⟩ := hM.exists_mem_forall_exists_mem_of_definable (R := fun z μ ↦
      ∃ π, ∃ r : P.Cond, z = pair π r.val ∧ ∃ τ : Fin 2 → P.groundNames,
        (∀ i, P.IsNameCode (![π, μ] i) ∧ P.decodeName (![π, μ] i) = τ i) ∧
          PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 r)
    (definable_exists_eq_pair_forces hM φ v)
    (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem hxM)) P.carrier.prop)
  -- The valuation of a ground name `ρ` contains the valuations of the names coded in `b`.
  obtain ⟨ρ, hρ, hρb⟩ := exists_mem_groundNames_forall_mem_mk_val (P := P) hM hbM
  refine ⟨PName.toExtension (G : Set P.Cond) ⟨ρ, hρ⟩, fun X hX ⟨Y, hXY⟩ ↦ ?_⟩
  -- The element `X` of `A` is the valuation of `π`, for a pair `⟨π, q⟩ ∈ x` with `q ∈ G`.
  obtain ⟨π, q, -, hπ, hXe⟩ := mem_mk_val_decodeName_iff.1
    (by simpa only [PName.coe_toExtension] using hX)
  have hπM : π ∈ M := hM.mem_of_pair_mem_left (hM.mem_trans hπ hxM)
  have hπ' : P.IsNameCode π := (hx.of_pair_mem hπ).1
  obtain rfl : X = PName.toExtension (G : Set P.Cond)
      ⟨P.decodeName π, decodeName_mem_groundNames hπM hπ'⟩ :=
    Subtype.ext (by rw [PName.coe_toExtension]; exact hXe)
  -- Some condition `r ∈ G` forces `φ` at `π` and a name `μ'` of `Y`.
  obtain ⟨⟨τY, hτY⟩, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) Y
  obtain ⟨μ', hμ'M, hμ', rfl⟩ := mem_groundNames_iff.1 hτY
  obtain ⟨r, hr, hF⟩ := (realize_sumElim_toExtension_iff hM hG φ v
    ![⟨P.decodeName π, decodeName_mem_groundNames hπM hπ'⟩, ⟨P.decodeName μ', hτY⟩]).1 hXY
  -- So `b` contains a name code `μ` with `r ⊩ φ(π, μ)`.
  have hπr : pair π r.val ∈ prod (⋃₀ ⋃₀ x) (P.carrier : ZFSet.{u}) :=
    mem_prod.2 ⟨π, mem_sUnion_of_mem (mem_singleton.2 rfl)
      (mem_sUnion_of_mem (singleton_mem_pair π q.val) hπ), r.val, r.mem_carrier, rfl⟩
  obtain ⟨μ, hμb, π₁, r₁, he, τ, hτ, hF'⟩ := hb _ hπr
    ⟨μ', hμ'M, π, r, rfl, _, fun i ↦ by fin_cases i <;> exact ⟨by assumption, rfl⟩, hF⟩
  obtain ⟨rfl, hr₁⟩ := pair_inj.1 he
  obtain rfl : r = r₁ := Cond.ext hr₁
  obtain ⟨hμ, hτ₁⟩ := hτ 1
  obtain ⟨-, hτ₀⟩ := hτ 0
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ hτ₀ hτ₁
  refine ⟨PName.toExtension (G : Set P.Cond) (τ 1), ?_, ?_⟩
  · rw [PName.coe_toExtension, PName.coe_toExtension, ← hτ₁]
    exact hρb _ G.nonempty μ hμb hμ
  · -- By the truth lemma, `φ` holds at the valuations of `π` and `μ`.
    have h := (realize_sumElim_toExtension_iff hM hG φ v τ).2 ⟨r, hr, hF'⟩
    rwa [show τ 0 = ⟨P.decodeName π, decodeName_mem_groundNames hπM hπ'⟩ from
      Subtype.ext hτ₀.symm] at h

/-- **The generic extension satisfies Replacement.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the valuations at
`G` of the ground names, satisfies the instance of the Replacement schema for every formula of set
theory whose parameters are indexed by a finite type. -/
theorem realize_replacement_extension {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (φ : Language.set.Formula (α ⊕ Fin 2)) :
    PName.extension P.groundNames G ⊨ set.replacement φ := by
  rw [set.realize_replacement]
  intro w A hA
  obtain ⟨B, hB⟩ := exists_forall_exists_mem_realize_extension hM hG φ w A
  refine ⟨B, fun X hX ↦ ?_⟩
  rw [relMap_mem_substructure] at hX
  obtain ⟨Y, hY, h⟩ := hB X hX (hA X ((relMap_mem_substructure _).2 hX)).exists
  exact ⟨Y, (relMap_mem_substructure _).2 hY, h⟩

omit hM [Finite α] in
/-- The formula `∃ X, X ∈ A ∧ φ(X, Y)` with the distinguished variable `Y`, the parameters of `φ`
and the further parameter `A`. -/
private abbrev imageFormula (φ : Language.set.Formula (α ⊕ Fin 2)) :
    Language.set.Formula ((α ⊕ Fin 1) ⊕ Fin 1) :=
  ∃' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inl (Sum.inr 0)))) ⊓
    BoundedFormula.relabel (k := 0)
      (Sum.elim (fun a ↦ Sum.inl (Sum.inl (Sum.inl a))) ![Sum.inr 0, Sum.inl (Sum.inr 0)]) φ)

omit hM [M ⊨ Theory.zf] [Finite α] in
/-- In a substructure of the universe of sets, `∃ X, X ∈ A ∧ φ(X, Y)` holds when some `X ∈ A`
satisfies `φ(X, Y)`. -/
private theorem realize_imageFormula {S : Language.set.Substructure ZFSet.{u}}
    (φ : Language.set.Formula (α ⊕ Fin 2)) (v : α ⊕ Fin 1 → S) (Y : S) :
    (imageFormula φ).Realize (Sum.elim v ![Y]) ↔
      ∃ X : S, (X : ZFSet.{u}) ∈ (v (Sum.inr 0) : ZFSet.{u}) ∧
        φ.Realize (Sum.elim (v ∘ Sum.inl) ![X, Y]) := by
  simp only [imageFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_relabel]
  refine exists_congr fun X ↦ and_congr (by simp [Fin.snoc]) (iff_of_eq (congrArg₂ _ ?_ ?_))
  · funext i
    rcases i with a | i
    · rfl
    · fin_cases i <;> simp [Fin.snoc]
  · exact Subsingleton.elim _ _

/-- **The image of a function in the generic extension.** Let `M` be a transitive model of ZF, `P`
a preorder coded in `M`, and `G` a filter generic over `M`. For a formula `φ(X, Y)` of set theory
with parameters indexed by a finite type, values `w` of the parameters in the extension `M[G]`,
and an element `A` of `M[G]` on which `φ` is single valued, the image
`{Y | ∃ X ∈ A, φ(X, Y)}` computed in `M[G]` is an element of `M[G]`. -/
theorem exists_forall_mem_iff_exists_mem_realize_extension {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.Formula (α ⊕ Fin 2))
    (w : α → PName.extension P.groundNames G) (A : PName.extension P.groundNames G)
    (hφ : ∀ X : PName.extension P.groundNames G, (X : ZFSet.{u}) ∈ (A : ZFSet.{u}) →
      ∀ Y Y', φ.Realize (Sum.elim w ![X, Y]) → φ.Realize (Sum.elim w ![X, Y']) → Y = Y') :
    ∃ B : PName.extension P.groundNames G, ∀ Y : PName.extension P.groundNames G,
      (Y : ZFSet.{u}) ∈ (B : ZFSet.{u}) ↔
        ∃ X : PName.extension P.groundNames G, (X : ZFSet.{u}) ∈ (A : ZFSet.{u}) ∧
          φ.Realize (Sum.elim w ![X, Y]) := by
  -- Separate the set given by Collection by the formula `∃ X, X ∈ A ∧ φ(X, Y)`.
  obtain ⟨B', hB'⟩ := exists_forall_exists_mem_realize_extension hM hG φ w A
  obtain ⟨B, hB⟩ := (set.realize_separation _).1
    (realize_separation_extension hM hG (imageFormula φ)) (Sum.elim w ![A]) B'
  refine ⟨B, fun Y ↦ ?_⟩
  simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_imageFormula, Sum.elim_comp_inl, Sum.elim_inr] at hB
  rw [hB]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨X, hX, hXY⟩ ↦ ⟨?_, X, hX, hXY⟩⟩
  -- The value given by Collection at `X` is `Y`, since `φ` is single valued on `A`.
  obtain ⟨Y', hY', hXY'⟩ := hB' X hX ⟨Y, hXY⟩
  rwa [hφ X hX Y Y' hXY hXY']

end TauCeti.Forcing.CodedPreorder
