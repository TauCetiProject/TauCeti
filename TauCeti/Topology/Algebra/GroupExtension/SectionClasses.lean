/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.Pullback

/-!
# Restriction of continuous section classes

In a square of profinite group extensions inducing an isomorphism on the kernels, a continuous
splitting of the target restricts to the source. Its composite with the map of total groups is
the original splitting composed with the map of base groups. Conjugating it by a kernel
element conjugates the restricted splitting by the inverse image of that element, so restriction
defines a map on kernel-conjugacy classes. This is the group-theoretic descent used when restricting
arithmetic fundamental-group sections to a decomposition group.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1.
-/

public section

namespace GroupExtension

variable {N E Q : Type*} [Group N] [Group E] [Group Q]
  [TopologicalSpace E] [TopologicalSpace Q]

/-- Continuous splittings of an extension modulo conjugation by its kernel. -/
def ContinuousConjClasses (S : GroupExtension N E Q) :=
  Quotient ((IsConj.setoid S).comap (Subtype.val : {s : S.Splitting // Continuous ⇑s} → _))

namespace ContinuousConjClasses

variable {S : GroupExtension N E Q}

/-- The kernel-conjugacy class of a continuous splitting. -/
def mk (s : S.Splitting) (hs : Continuous ⇑s) : S.ContinuousConjClasses := Quotient.mk _ ⟨s, hs⟩

/-- Two continuous splittings represent the same class exactly when they are kernel-conjugate. -/
@[simp]
theorem mk_eq_mk_iff (s t : S.Splitting) (hs : Continuous ⇑s) (ht : Continuous ⇑t) :
    mk s hs = mk t ht ↔ S.IsConj s t := Quotient.eq

/-- Every continuous section class has a continuous splitting as a representative. -/
theorem exists_rep (c : S.ContinuousConjClasses) : ∃ s hs, mk s hs = c := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.mk_surjective c
  exact ⟨s, hs, rfl⟩

end ContinuousConjClasses

section Restriction

variable {N' E' G : Type*} [Group N'] [Group E'] [Group G]
  [TopologicalSpace E'] [TopologicalSpace G] [CompactSpace E'] [T2Space G] [T2Space E]
  {S : GroupExtension N E Q} {T : GroupExtension N' E' G}
  (q : G →ₜ* Q) (φ : E' →ₜ* E) (e : N' ≃* N)
  (hinl : φ.toMonoidHom.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ.toMonoidHom = q.toMonoidHom.comp T.rightHom)
  (hT : Continuous T.rightHom)

namespace Splitting

include e hinl hπ hT in
private theorem existsUnique_restrictOfPullback (s : S.Splitting) (hs : Continuous ⇑s) :
    ∃! t : T.Splitting, Continuous ⇑t ∧ ∀ g, φ (t g) = s (q g) :=
  S.existsUnique_continuous_splitting_of_lift _ T _ e hinl hπ hT φ.continuous
    ((⟨s.toMonoidHom, hs⟩ : Q →ₜ* E).comp q)
    (MonoidHom.ext fun g ↦ s.rightHom_splitting (q g))

/-- Restrict a continuous splitting across a square of extensions that identifies the kernels. -/
noncomputable def restrictOfPullback (s : S.Splitting) (hs : Continuous ⇑s) : T.Splitting :=
  (existsUnique_restrictOfPullback q φ e hinl hπ hT s hs).choose

/-- The restriction is a continuous splitting of the source extension. -/
theorem continuous_restrictOfPullback (s : S.Splitting) (hs : Continuous ⇑s) :
    Continuous ⇑(restrictOfPullback q φ e hinl hπ hT s hs) :=
  (existsUnique_restrictOfPullback q φ e hinl hπ hT s hs).choose_spec.1.1

/-- The restriction lifts the original splitting composed with the base map. -/
@[simp]
theorem apply_restrictOfPullback (s : S.Splitting) (hs : Continuous ⇑s) (g : G) :
    φ (restrictOfPullback q φ e hinl hπ hT s hs g) = s (q g) :=
  (existsUnique_restrictOfPullback q φ e hinl hπ hT s hs).choose_spec.1.2 g

/-- Equality with the restricted splitting is characterized by its values in the target total
group. -/
theorem eq_restrictOfPullback_iff (s : S.Splitting) (hs : Continuous ⇑s) (t : T.Splitting) :
    t = restrictOfPullback q φ e hinl hπ hT s hs ↔ ∀ g, φ (t g) = s (q g) := by
  constructor
  · rintro rfl g
    exact apply_restrictOfPullback q φ e hinl hπ hT s hs g
  · intro ht
    let F := S.equivPullback q.toMonoidHom T φ.toMonoidHom e hinl hπ
    apply DFunLike.ext _ _ fun g ↦ F.injective (Subtype.ext ?_)
    simp [F, ht g]

end Splitting

/-- A kernel conjugator survives restriction as its inverse image under the kernel isomorphism. -/
theorem IsConj.restrictOfPullback {s t : S.Splitting} (h : S.IsConj s t)
    (hs : Continuous ⇑s) (ht : Continuous ⇑t) :
    T.IsConj (Splitting.restrictOfPullback q φ e hinl hπ hT s hs)
      (Splitting.restrictOfPullback q φ e hinl hπ hT t ht) := by
  obtain ⟨n, hn⟩ := h
  let F := S.equivPullback q.toMonoidHom T φ.toMonoidHom e hinl hπ
  have hcoords (x : E') : (F.toMulEquiv x : G × E) = (T.rightHom x, φ x) :=
    S.coe_equivPullback_apply q.toMonoidHom T φ.toMonoidHom e hinl hπ x
  have hin (a : N') : φ (T.inl a) = S.inl (e a) := DFunLike.congr_fun hinl a
  refine ⟨e.symm n, funext fun g ↦ F.injective (Subtype.ext ?_)⟩
  rw [hcoords, hcoords]
  simp only [map_mul, map_inv, rightHom_inl,
    Splitting.rightHom_splitting, inv_one, one_mul, mul_one, Splitting.apply_restrictOfPullback,
    hin, e.apply_symm_apply]
  rw [congrFun hn (q g)]

namespace ContinuousConjClasses

/-- The restriction map on continuous section classes for a pullback square of extensions. -/
noncomputable def restrictOfPullback : S.ContinuousConjClasses → T.ContinuousConjClasses :=
  Quotient.map (fun s ↦ ⟨Splitting.restrictOfPullback q φ e hinl hπ hT s.val s.property,
    Splitting.continuous_restrictOfPullback q φ e hinl hπ hT s.val s.property⟩)
    (fun {s t} h ↦ IsConj.restrictOfPullback q φ e hinl hπ hT h s.property t.property)

/-- On a representative, restriction takes the class of the restricted splitting. -/
@[simp]
theorem restrictOfPullback_mk (s : S.Splitting) (hs : Continuous ⇑s) :
    restrictOfPullback q φ e hinl hπ hT (mk s hs) =
      mk (Splitting.restrictOfPullback q φ e hinl hπ hT s hs)
        (Splitting.continuous_restrictOfPullback q φ e hinl hπ hT s hs) := (rfl)

/-- Compatible continuous splittings in the two extensions give corresponding section classes. -/
theorem restrictOfPullback_mk_eq (s : S.Splitting) (hs : Continuous ⇑s)
    (t : T.Splitting) (ht : Continuous ⇑t) (h : ∀ g, φ (t g) = s (q g)) :
    restrictOfPullback q φ e hinl hπ hT (mk s hs) = mk t ht := by
  have he := (Splitting.eq_restrictOfPullback_iff q φ e hinl hπ hT s hs t).mpr h
  exact (restrictOfPullback_mk q φ e hinl hπ hT s hs).trans
    ((mk_eq_mk_iff _ _ _ _).mpr (he ▸ IsConj.refl T t))

end ContinuousConjClasses

end Restriction

end GroupExtension
