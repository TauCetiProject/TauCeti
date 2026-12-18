/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import TauCeti.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.Algebra.Homology.TotalComplex.Functor
public import TauCeti.Algebra.Homology.TotalComplex.ObjectProperty
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# Total complexes of finite sequences of homotopy K-sheaves

A finite sequence `F_a ⟶ F_(a+1) ⟶ ⋯ ⟶ F_b` of K-presheaves of cochain complexes whose adjacent
maps compose to zero is a K-presheaf `F` of double complexes indexed by `ℤ × ℤ` whose columns
`K ↦ (F K).X p` vanish for `p ∉ [a, b]`. Its total complex
`K ↦ Tot (F K)`, in degree `n` the sum of the `(F K).X p` in degree `n - p`, is the K-presheaf
`F.totalComplex (ComplexShape.up ℤ)` (`CategoryTheory.Functor.totalComplex`).

**Pardon's Lemma A.2.11** (`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`). If every column of
`F` is a homotopy K-sheaf, then so is the total complex. For two columns this is the case of
mapping cones (`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`). Virtual cochain complexes
of implicit atlases are assembled from homotopy K-sheaves by such finite totals, for instance the
flag totals of interval diagrams, and this lemma is what keeps them homotopy K-sheaves.

The proof applies the general statement for a property of functors closed under isomorphisms,
extensions and shifts and containing zero (`CategoryTheory.ObjectProperty.prop_totalComplex`):
homotopy K-sheaves are closed under extensions
(`CategoryTheory.ShortComplex.ShortExact.isHomotopyKSheaf_X₂`) and shifts
(`TopCat.KPresheaf.IsHomotopyKSheaf.comp_shiftFunctor`). The same statement for the
Mayer–Vietoris axiom alone (`TopCat.KPresheaf.mayerVietorisProperty_totalComplex`) needs no
colimit assumptions; it is used for the total Čech complexes of finite compact covers. The same
statement for the colimit axiom alone
(`TopCat.KPresheaf.exists_isColimit_quasiIso_desc_totalComplex`) applies to totals of complexes of
K-presheaves which are not homotopy K-sheaves, such as the degree `0` cohomology of pure homotopy
K-sheaves in Pardon's Proposition A.5.4.

**First-quadrant bicomplexes.** The flag totals of interval diagrams are total complexes of
bicomplexes indexed by `ℕ × ℕ` with homological differentials, read in cochain degrees `N - •`
through the embedding `n ↦ N - n` (`ComplexShape.embeddingUpIntLE N`). For a K-presheaf `G` of
such bicomplexes with finitely many nonzero rows, the total complex read in cochain degrees
`N - •` is a homotopy K-sheaf as soon as each row `q`, read in cochain degrees `N - q - •`, is one
(`TopCat.KPresheaf.isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor`).
The proof is the same induction, splitting off the row `0` by the degreewise split short exact
sequence `row 0 ⟶ Tot ⟶ Tot (rows ≥ 1)[1]` (`HomologicalComplex₂.rowZeroShortComplex`); the rows
`≥ 1` placed one degree higher and read in cochain degrees `N - •` are read in cochain degrees
`N - 1 - •` (`ComplexShape.Embedding.extendFunctorCompExtendFunctorIso`).

## Main results

* `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`: the total complex of a K-presheaf of double
  complexes with finitely many nonzero columns, all homotopy K-sheaves, is a homotopy K-sheaf.
* `TopCat.KPresheaf.mayerVietorisProperty_totalComplex`: the same for the Mayer–Vietoris axiom.
* `TopCat.KPresheaf.exists_isColimit_quasiIso_desc_totalComplex`: the same for the colimit axiom.
* `TopCat.KPresheaf.isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor`:
  the same for first-quadrant bicomplexes with finitely many nonzero rows, read in cochain
  degrees.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.2, Definition A.2.5 and
  Lemma A.2.11.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]

/-- **Pardon's Lemma A.2.11 for the Mayer–Vietoris axiom.** Let `F` be a K-presheaf of double
complexes indexed by `ℤ × ℤ` with `F_p = (F -).X p = 0` for `p ∉ [a, b]`. If every `F_p` with
`a ≤ p ≤ b` satisfies the Mayer–Vietoris axiom, then so does the total complex `K ↦ Tot (F K)`. -/
theorem mayerVietorisProperty_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b →
      mayerVietorisProperty X C (F ⋙ HomologicalComplex.eval _ _ p)) :
    mayerVietorisProperty X C (F.totalComplex (ComplexShape.up ℤ)) :=
  (mayerVietorisProperty X C).prop_totalComplex
    (fun _ n h ↦ mayerVietorisProperty_comp_shiftFunctor h n) F a b hF hcol

variable [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]

/-- **Pardon, Lemma A.2.11.** Let `F` be a K-presheaf of double complexes indexed by `ℤ × ℤ`, that
is a sequence `⋯ ⟶ F_p ⟶ F_(p+1) ⟶ ⋯` of K-presheaves of cochain complexes `F_p = (F -).X p`
whose adjacent maps compose to zero, and suppose that `F_p = 0` for `p ∉ [a, b]`. If every
`F_p` with `a ≤ p ≤ b` is a homotopy K-sheaf, then the total complex
`K ↦ Tot (F K)` is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b → IsHomotopyKSheaf (F ⋙ HomologicalComplex.eval _ _ p)) :
    IsHomotopyKSheaf (F.totalComplex (ComplexShape.up ℤ)) :=
  (isHomotopyKSheafProperty_iff _).1 <| (isHomotopyKSheafProperty X C).prop_totalComplex
    (fun _ n h ↦ (isHomotopyKSheafProperty_iff _).2
      (((isHomotopyKSheafProperty_iff _).1 h).comp_shiftFunctor n)) F a b hF
    fun p hp hp' ↦ (isHomotopyKSheafProperty_iff _).2 (hcol p hp hp')

section ColimitAxiom

variable (X C) in
/-- The K-presheaves of cochain complexes satisfying the colimit axiom, the third homotopy K-sheaf
axiom of Pardon (Definition A.2.5): for every compact set `K`, the map to `F(K)` from a colimit of
the `F(K')` over the compact neighbourhoods `K'` of `K` is a quasi-isomorphism. -/
private def colimitAxiomProperty : ObjectProperty (KPresheaf (CochainComplex C ℤ) X) :=
  fun F ↦ ∀ K : Compacts X,
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ F)) (hc : IsColimit c),
      QuasiIso (hc.desc (F.coconeOfCompacts K))

private instance : (colimitAxiomProperty X C).IsClosedUnderIsomorphisms :=
  ⟨fun e hF K ↦ exists_isColimit_quasiIso_desc_of_iso e K (hF K)⟩

open ZeroObject in
private instance : (colimitAxiomProperty X C).ContainsZero :=
  ⟨⟨0, isZero_zero _, IsHomotopyKSheaf.exists_isColimit_quasiIso_desc <|
    isHomotopyKSheaf_of_acyclic fun K ↦
      HomologicalComplex.acyclic_of_isZero _ ((isZero_zero _).obj (op K))⟩⟩

private instance : (colimitAxiomProperty X C).IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ K ↦ hS.exists_isColimit_quasiIso_desc_X₂ K (h₁ K) (h₃ K)⟩

/-- The shift `K ↦ F(K)⟦n⟧` satisfies the colimit axiom when `F` does: the shift by `1` is the
cokernel of `F ⟶ cone (𝟙 F)`, and `F` is the kernel of `cone (𝟙 F) ⟶ F⟦1⟧`, whose middle term is
acyclic. -/
private theorem colimitAxiomProperty_comp_shiftFunctor {F : KPresheaf (CochainComplex C ℤ) X}
    (hF : colimitAxiomProperty X C F) (n : ℤ) :
    colimitAxiomProperty X C (F ⋙ shiftFunctor (CochainComplex C ℤ) n) := by
  have hcone (F : KPresheaf (CochainComplex C ℤ) X) :
      colimitAxiomProperty X C (NatTrans.mappingConeFunctor (𝟙 F)) :=
    IsHomotopyKSheaf.exists_isColimit_quasiIso_desc <|
      isHomotopyKSheaf_of_acyclic (acyclic_mappingConeFunctor_id_obj F)
  refine (colimitAxiomProperty X C).prop_comp_shiftFunctor (fun F hF K ↦ ?_)
    (fun F hF K ↦ ?_) hF n
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).exists_isColimit_quasiIso_desc_X₃
      K (hF K) (hcone F K)
  · exact (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 F)).exists_isColimit_quasiIso_desc_X₁
      K (hcone F K) (hF K)

/-- **Pardon's Lemma A.2.11 for the colimit axiom.** Let `F` be a K-presheaf of double complexes
indexed by `ℤ × ℤ` with `F_p = (F -).X p = 0` for `p ∉ [a, b]`. If every `F_p` with `a ≤ p ≤ b`
satisfies the colimit axiom, then so does the total complex `K ↦ Tot (F K)`: for every compact
set `K`, the map to `Tot (F K)` from a colimit over the compact neighbourhoods of `K` is a
quasi-isomorphism. -/
theorem exists_isColimit_quasiIso_desc_totalComplex
    (F : KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X)
    [∀ K, (F.obj K).HasTotal (ComplexShape.up ℤ)] (a b : ℤ)
    (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))
    (hcol : ∀ p, a ≤ p → p ≤ b → ∀ K : Compacts X,
      ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙
          (F ⋙ HomologicalComplex.eval _ _ p))) (hc : IsColimit c),
        QuasiIso (hc.desc (coconeOfCompacts (F ⋙ HomologicalComplex.eval _ _ p) K)))
    (K : Compacts X) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙
        F.totalComplex (ComplexShape.up ℤ))) (hc : IsColimit c),
      QuasiIso (hc.desc (coconeOfCompacts (F.totalComplex (ComplexShape.up ℤ)) K)) :=
  (colimitAxiomProperty X C).prop_totalComplex
    (fun _ n h ↦ colimitAxiomProperty_comp_shiftFunctor h n) F a b hF hcol K

end ColimitAxiom

/-! ### First-quadrant bicomplexes read in cochain degrees -/

section FirstQuadrant

open ComplexShape HomologicalComplex₂

variable (G : KPresheaf (HomologicalComplex₂ C (down ℕ) (down ℕ)) X)

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The short complex `row 0 ⟶ Tot ⟶ Tot (rows ≥ 1)[1]` of the values of `G`, as a short complex
of K-presheaves of chain complexes. -/
private noncomputable def rowZeroKShortComplex : ShortComplex (KPresheaf (ChainComplex C ℕ) X) where
  X₁ := G ⋙ (HomologicalComplex.eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)
  X₂ := G ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ)
  X₃ := G ⋙ rowsSuccFunctor C ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ) ⋙
    (embeddingDownNatAdd 1).extendFunctor C
  f := { app K := rowZeroι (G.obj K), naturality _ _ h := rowZeroι_naturality (G.map h) }
  g := { app K := dropRowZero (G.obj K), naturality _ _ h := dropRowZero_naturality (G.map h) }
  zero := by
    ext K : 2
    exact rowZeroι_dropRowZero (G.obj K)

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The short complex `row 0 ⟶ Tot ⟶ Tot (rows ≥ 1)[1]`, read in cochain degrees `N - •`, is short
exact: it is split in each degree. -/
private lemma shortExact_rowZeroKShortComplex_map (N : ℤ) :
    ((rowZeroKShortComplex G).map
      ((Functor.whiskeringRight _ _ _).obj ((embeddingUpIntLE N).extendFunctor C))).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun K ↦
    -- at `K` it is the short complex `rowZeroShortComplex (G.obj K)` read in degrees `N - •`
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
      ((rowZeroShortComplex_shortExact (G.obj K)).extend (embeddingUpIntLE N))

/-- **Pardon's Lemma A.2.11 for first-quadrant bicomplexes.** Let `G` be a K-presheaf of
bicomplexes indexed by `ℕ × ℕ`, with homological differentials, whose rows `q ≥ n` vanish, and
let `N` be an integer. If every row `q < n`, the complex `p ↦ ((G K).X p).X q` read in cochain
degrees `N - q - •`, is a homotopy K-sheaf, then the total complex `K ↦ Tot (G K)` read in cochain
degrees `N - •` is a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor
    (n : ℕ) (N : ℤ) (hG : ∀ K p q, n ≤ q → IsZero (((G.obj K).X p).X q))
    (hrow : ∀ q < n, IsHomotopyKSheaf (G ⋙
      (HomologicalComplex.eval C (down ℕ) q).mapHomologicalComplex (down ℕ) ⋙
        (embeddingUpIntLE (N - q)).extendFunctor C)) :
    IsHomotopyKSheaf (G ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ) ⋙
      (embeddingUpIntLE N).extendFunctor C) := by
  induction n generalizing G N with
  | zero =>
    -- all terms vanish, so the total complex vanishes in every degree
    refine isHomotopyKSheaf_of_acyclic fun K k ↦ HomologicalComplex.ExactAt.of_isZero ?_
    by_cases hk : ∃ m, (embeddingUpIntLE N).f m = k
    · obtain ⟨m, rfl⟩ := hk
      exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (total.hom_ext _ fun p q _ ↦
        (hG (op K) p q q.zero_le).eq_of_src _ _)) (((G.obj (op K)).total _).extendXIso _ rfl)
    · exact ((G.obj (op K)).total _).isZero_extend_X _ k (not_exists.1 hk)
  | succ n ih =>
    -- The rows `≥ 1`, placed one degree higher and read in degrees `N - •`, are read in degrees
    -- `N - 1 - •`, where the induction hypothesis applies to them.
    have he : ∀ m : ℕ, (embeddingUpIntLE N).f ((embeddingDownNatAdd 1).f m) =
        (embeddingUpIntLE (N - 1)).f m := fun m ↦ by
      simp only [embeddingDownNatAdd_f, embeddingUpIntLE_f]
      push_cast
      ring
    have h₃ := ih (G ⋙ rowsSuccFunctor C) (N - 1)
      (fun K p q hq ↦ hG K p (q + 1) (by omega)) fun q hq ↦ by
        have hN : N - 1 - (q : ℤ) = N - ((q + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [hN]
        -- the row `q` of `rowsSucc K` is, up to reducible unfolding of the abbreviation
        -- `rowsSucc`, the row `q + 1` of `K`
        exact hrow (q + 1) (by omega)
    have h₁ := hrow 0 n.succ_pos
    rw [Nat.cast_zero, sub_zero] at h₁
    refine (shortExact_rowZeroKShortComplex_map G N).isHomotopyKSheaf_X₂ h₁ (h₃.of_iso ?_)
    exact Functor.isoWhiskerLeft (G ⋙ rowsSuccFunctor C ⋙ totalFunctor C (down ℕ) (down ℕ) (down ℕ))
      (Embedding.extendFunctorCompExtendFunctorIso C he).symm

end FirstQuadrant

end TopCat.KPresheaf
