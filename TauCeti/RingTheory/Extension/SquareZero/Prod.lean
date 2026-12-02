/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Extension.SquareZero.Basic

/-!
# Fibre products of square-zero extensions

Given two square-zero extensions `E → B` (kernel `M`) and `F → B` (kernel `N`) over a commutative
ring `A`, their fibre product `E ×_B F` (`TauCeti.SquareZeroExtension.fiberProduct`) is a
square-zero extension of `B` by `M × N` (`TauCeti.SquareZeroExtension.prod`). Taking
`F = squareZero A B N` yields `E ×_B (B ⊕ N)` as a square-zero extension of `B` by `M × N`, so
`E ×_B (B ⊕ N) → B` is surjective with square-zero kernel.

## Main definitions

* `TauCeti.SquareZeroExtension.fiberProduct`, `fiberProductLift`: the fibre product subalgebra
  `E ×_B F ⊆ E × F` and its universal property.
* `TauCeti.SquareZeroExtension.prod`, `prodMk`, `prodFst`, `prodSnd`: the fibre product `E ×_B F`
  as a square-zero extension of `B` by `M × N`, its element constructor, and its projections.
* `TauCeti.SquareZeroExtension.prodMap`: functoriality of `prod` on morphisms of extensions.
* `TauCeti.SquareZeroExtension.Splitting.prod`: product of splittings of `E` and `F`.

## Main results

* `TauCeti.SquareZeroExtension.mem_fiberProduct`, `coe_fiberProductLift_apply`,
  `prodFst_fiberProductLift`, `prodSnd_fiberProductLift`, `π_fiberProductLift`: membership and
  universal-property lemmas for `fiberProduct` and `fiberProductLift`.
* `TauCeti.SquareZeroExtension.prodFst_prodMk`, `prodSnd_prodMk`, `π_prodMk`,
  `prodMk_prodFst_prodSnd`, `π_prodFst`, `π_prodSnd`, `prodFst_ι`, `prodSnd_ι`, `prod_ring_ext`:
  constructor, projection, kernel, and extensionality lemmas.
* `TauCeti.SquareZeroExtension.prodFst_prodMap`, `prodSnd_prodMap`, `prodMap_id`, `prodMap_comp`:
  functoriality laws for `prodMap`.
* `TauCeti.SquareZeroExtension.Splitting.prodFst_prod`, `Splitting.prodSnd_prod`: projections of
  the product splitting.

## Provenance

Adapted and generalized from `New.Variety.HodgeTatePair.PairRing` and
`New.Variety.HodgeTatePair.isSquareZero_toGeneric` in `src/Lib/PadicComparison/HodgeTate/Map.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

universe w w' u v t s c

namespace TauCeti.SquareZeroExtension

open CategoryTheory

variable {A : Type u} {B : Type v} {M : Type t} {N : Type s}
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

section Prod

variable (E : SquareZeroExtension.{w} A B M) (F : SquareZeroExtension.{w'} A B N)

/-- The fibre product `E ×_B F` of two square-zero extensions of `B`: the pairs `(x, y)` with
`π_E x = π_F y`. -/
@[expose] def fiberProduct : Subalgebra A (E.Ring × F.Ring) :=
  AlgHom.equalizer (E.π.comp (AlgHom.fst A E.Ring F.Ring)) (F.π.comp (AlgHom.snd A E.Ring F.Ring))

variable {E F} in
@[simp] theorem mem_fiberProduct {p : E.Ring × F.Ring} :
    p ∈ fiberProduct E F ↔ E.π p.fst = F.π p.snd :=
  Iff.rfl

/-- The fibre product `E ×_B F` of two square-zero extensions of `B` by `M` and `N`. -/
-- The body is exposed so that the ring of `E.prod F` is known to be `fiberProduct E F`.
@[expose] def prod : SquareZeroExtension.{max w w'} A B (M × N) where
  Ring := fiberProduct E F
  π := E.π.comp ((AlgHom.fst A E.Ring F.Ring).comp (fiberProduct E F).val)
  π_surjective b := by
    obtain ⟨x, hx⟩ := E.π_surjective b
    obtain ⟨y, hy⟩ := F.π_surjective b
    exact ⟨⟨(x, y), hx.trans hy.symm⟩, hx⟩
  ι :=
    { toFun p := ⟨(E.ι p.fst, F.ι p.snd), by simp⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero E.ι) (map_zero F.ι))
      map_add' p q := Subtype.ext (Prod.ext (map_add E.ι p.fst q.fst) (map_add F.ι p.snd q.snd)) }
  ι_injective p q h := Prod.ext (E.ι_injective (congrArg (fun x ↦ x.val.fst) h))
    (F.ι_injective (congrArg (fun x ↦ x.val.snd) h))
  exact x := by
    refine ⟨fun hx ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ E.π_ι p.fst⟩
    have heq : E.π x.val.fst = F.π x.val.snd := mem_fiberProduct.mp x.property
    obtain ⟨m, hm⟩ := (E.exact x.val.fst).mp hx
    obtain ⟨n, hn⟩ := (F.exact x.val.snd).mp (heq.symm.trans hx)
    exact ⟨(m, n), Subtype.ext (Prod.ext hm hn)⟩
  mul_ι x p := Subtype.ext <| Prod.ext (E.mul_ι x.val.fst p.fst) <|
    (F.mul_ι x.val.snd p.snd).trans <| by
      have heq : E.π x.val.fst = F.π x.val.snd := mem_fiberProduct.mp x.property
      rw [← heq]; rfl

/-- Construct an element of the fibre product `E ×_B F` from compatible elements of `E` and `F`. -/
def prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) : (E.prod F).Ring := ⟨(x, y), h⟩

/-- The first projection `(E ×_B F) →ₐ[A] E`. -/
def prodFst : (E.prod F).Ring →ₐ[A] E.Ring :=
  (AlgHom.fst A E.Ring F.Ring).comp (fiberProduct E F).val

/-- The second projection `(E ×_B F) →ₐ[A] F`. -/
def prodSnd : (E.prod F).Ring →ₐ[A] F.Ring :=
  (AlgHom.snd A E.Ring F.Ring).comp (fiberProduct E F).val

@[simp] theorem prodFst_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    prodFst E F (prodMk E F x y h) = x := (rfl)
@[simp] theorem prodSnd_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    prodSnd E F (prodMk E F x y h) = y := (rfl)
@[simp] theorem π_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    (E.prod F).π (prodMk E F x y h) = E.π x := (rfl)
@[simp] theorem prodMk_prodFst_prodSnd (z : (E.prod F).Ring)
    (h : E.π (prodFst E F z) = F.π (prodSnd E F z)) :
    prodMk E F (prodFst E F z) (prodSnd E F z) h = z := (rfl)

@[simp] theorem π_prodFst (x : (E.prod F).Ring) : E.π (prodFst E F x) = (E.prod F).π x := (rfl)
@[simp] theorem π_prodSnd (x : (E.prod F).Ring) : F.π (prodSnd E F x) = (E.prod F).π x :=
  (mem_fiberProduct.mp x.property).symm
@[simp] theorem prodFst_ι (p : M × N) : prodFst E F ((E.prod F).ι p) = E.ι p.fst := (rfl)
@[simp] theorem prodSnd_ι (p : M × N) : prodSnd E F ((E.prod F).ι p) = F.ι p.snd := (rfl)

@[ext]
theorem prod_ring_ext {E : SquareZeroExtension.{w} A B M} {F : SquareZeroExtension.{w'} A B N}
    {x y : (E.prod F).Ring} (h₁ : prodFst E F x = prodFst E F y)
    (h₂ : prodSnd E F x = prodSnd E F y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

section Lift

variable {E F} {C : Type c} [Semiring C] [Algebra A C] (f : C →ₐ[A] E.Ring) (g : C →ₐ[A] F.Ring)
  (h : ∀ x, E.π (f x) = F.π (g x))

/-- The universal property of the fibre product: two algebra maps to `E` and `F` that agree after
projecting to `B` define an algebra map to `E ×_B F`. -/
@[expose] def fiberProductLift : C →ₐ[A] fiberProduct E F :=
  (f.prod g).codRestrict _ h

@[simp]
theorem coe_fiberProductLift_apply (x : C) :
    (fiberProductLift f g h x : E.Ring × F.Ring) = (f x, g x) :=
  (rfl)

@[simp]
theorem prodFst_fiberProductLift (x : C) : prodFst E F (fiberProductLift f g h x) = f x :=
  (rfl)

@[simp]
theorem prodSnd_fiberProductLift (x : C) : prodSnd E F (fiberProductLift f g h x) = g x :=
  (rfl)

@[simp]
theorem π_fiberProductLift (x : C) : (E.prod F).π (fiberProductLift f g h x) = E.π (f x) :=
  (rfl)

end Lift

end Prod

section Splitting

variable {E : SquareZeroExtension.{w} A B M} {F : SquareZeroExtension.{w'} A B N}
  (s : E.Splitting) (t : F.Splitting)

/-- Product of splittings of `E` and `F`, giving a splitting of `E ×_B F`. -/
def Splitting.prod : (E.prod F).Splitting where
  toAlgHom := fiberProductLift s.toAlgHom t.toAlgHom
    fun b ↦ (s.π_toAlgHom b).trans (t.π_toAlgHom b).symm
  π_toAlgHom b := (π_fiberProductLift _ _ _ b).trans (s.π_toAlgHom b)

@[simp]
theorem Splitting.prodFst_prod (b : B) :
    prodFst E F ((s.prod t).toAlgHom b) = s.toAlgHom b :=
  prodFst_fiberProductLift _ _ _ b

@[simp]
theorem Splitting.prodSnd_prod (b : B) :
    prodSnd E F ((s.prod t).toAlgHom b) = t.toAlgHom b :=
  prodSnd_fiberProductLift _ _ _ b

end Splitting

section Map

variable {E E' : SquareZeroExtension.{w} A B M} {F F' : SquareZeroExtension.{w'} A B N}
  (e : E ⟶ E') (f : F ⟶ F')

/-- Functoriality of `prod` on morphisms of square-zero extensions. -/
def prodMap : E.prod F ⟶ E'.prod F' where
  toAlgHom := fiberProductLift (e.toAlgHom.comp (prodFst E F)) (f.toAlgHom.comp (prodSnd E F))
    fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, e.π_toAlgHom, f.π_toAlgHom, π_prodFst, π_prodSnd]
  π_toAlgHom x := (π_fiberProductLift _ _ _ x).trans <| by
    rw [AlgHom.comp_apply, e.π_toAlgHom, π_prodFst]
  toAlgHom_ι p := by
    ext
    · exact (prodFst_fiberProductLift _ _ _ _).trans <| by
        rw [AlgHom.comp_apply, prodFst_ι, e.toAlgHom_ι, prodFst_ι]
    · exact (prodSnd_fiberProductLift _ _ _ _).trans <| by
        rw [AlgHom.comp_apply, prodSnd_ι, f.toAlgHom_ι, prodSnd_ι]

@[simp]
theorem prodFst_prodMap (x : (E.prod F).Ring) :
    prodFst E' F' ((prodMap e f).toAlgHom x) = e.toAlgHom (prodFst E F x) :=
  prodFst_fiberProductLift _ _ _ x

@[simp]
theorem prodSnd_prodMap (x : (E.prod F).Ring) :
    prodSnd E' F' ((prodMap e f).toAlgHom x) = f.toAlgHom (prodSnd E F x) :=
  prodSnd_fiberProductLift _ _ _ x

end Map

@[simp]
theorem prodMap_id (E : SquareZeroExtension.{w} A B M) (F : SquareZeroExtension.{w'} A B N) :
    prodMap (𝟙 E) (𝟙 F) = 𝟙 (E.prod F) := by
  ext x
  · simp only [prodFst_prodMap, id_toAlgHom, AlgHom.id_apply]
  · simp only [prodSnd_prodMap, id_toAlgHom, AlgHom.id_apply]

theorem prodMap_comp {E E' E'' : SquareZeroExtension.{w} A B M}
    {F F' F'' : SquareZeroExtension.{w'} A B N}
    (e : E ⟶ E') (e' : E' ⟶ E'') (f : F ⟶ F') (f' : F' ⟶ F'') :
    prodMap (e ≫ e') (f ≫ f') = prodMap e f ≫ prodMap e' f' := by
  ext x
  · simp only [prodFst_prodMap, comp_toAlgHom, AlgHom.comp_apply]
  · simp only [prodSnd_prodMap, comp_toAlgHom, AlgHom.comp_apply]

end TauCeti.SquareZeroExtension
