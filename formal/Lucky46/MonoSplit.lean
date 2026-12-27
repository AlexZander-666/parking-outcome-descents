import Lucky46.Four

namespace Lucky46

variable {d : Bool} {x a b c : ℕ} {l r w : Word}

lemma prior_asymm (h : prior d a b) : ¬ prior d b a := by
  cases d <;> simp [prior] at * <;> omega

lemma prior_trans (h : prior d a b) (k : prior d b c) : prior d a c := by
  cases d <;> simp [prior] at * <;> omega

lemma prior_nodup (h : w.Pairwise (prior d)) : w.Nodup :=
  h.imp (S := fun x y ↦ x ≠ y) fun {_ _} h' eq ↦ prior_asymm h' (by simpa [eq] using h')

lemma before_all (h : (x :: w).Pairwise (prior d)) (hp : (l++r).Perm w) :
    (∀ y ∈ l, prior d x y) ∧ (∀ y ∈ r, prior d x y) :=
  let h' := (List.pairwise_cons.mp h).1
  ⟨fun y hy ↦ h' y (hp.subset (List.mem_append_left r hy)),
   fun y hy ↦ h' y (hp.subset (List.mem_append_right l hy))⟩

lemma left_sorted (hn : (l ++ x :: r).Nodup) (hl : ∀ y ∈ l, prior d x y)
    (ha : Avoid (monoPat d) (l ++ x :: r)) : l.Pairwise (prior d) :=
  List.pairwise_iff_forall_sublist.mpr fun {a b} sub ↦
    let hne := pair_ne (List.nodup_append.mp hn).1 sub
    let triple : [a,b,x].Sublist (l ++ x :: r) :=
      sub.append (List.singleton_sublist.mpr List.mem_cons_self)
    (reverse_prior hne.symm).mp fun h ↦ ha triple
      (matches_mono.mpr ⟨h,hl b (sub.subset (by simp))⟩)


lemma triple_insert (hs : [a,b,c].Sublist (l ++ x :: r)) :
    [a,b,c].Sublist (l++r) ∨ (a=x ∧ b ∈ r) ∨ (b=x ∧ c ∈ r) ∨
      (c=x ∧ [a,b].Sublist l) := by
  obtain ⟨p,q,h,hl,hr⟩ := List.sublist_append_iff.mp hs
  rcases List.sublist_cons_iff.mp hr with hq | ⟨s,rfl,hs'⟩
  · exact .inl (h.symm ▸ hl.append hq)
  · simp only [List.cons_eq_append_iff,List.cons.injEq,List.nil_eq_append_iff] at h

    rcases h with ⟨rfl,rfl,rfl⟩ |
      ⟨_,rfl,⟨rfl,rfl,rfl⟩ | ⟨_,rfl,⟨rfl,rfl,rfl⟩ | ⟨_,_,_,hne⟩⟩⟩
    · exact .inr (.inl ⟨rfl,hs'.subset (by simp)⟩)
    · exact .inr (.inr (.inl ⟨rfl,List.singleton_sublist.mp hs'⟩))
    · exact .inr (.inr (.inr ⟨rfl,hl⟩))
    · contradiction

lemma insert_safe (hr : ∀ y ∈ r, prior d x y) (sorted : l.Pairwise (prior d))
    (ha : Avoid (monoPat d) (l++r)) : Avoid (monoPat d) (l++x :: r) :=
  fun _ b c sub hm ↦
    let h := matches_mono.mp hm
    (triple_insert sub).elim (fun old ↦ ha old hm) fun occ ↦
      occ.elim (fun ⟨eq,hb⟩ ↦ prior_asymm (hr b hb) (eq ▸ h.1)) fun occ' ↦
      occ'.elim (fun ⟨eq,hc⟩ ↦ prior_asymm (hr c hc) (eq ▸ h.2))
        (fun ⟨_,ab⟩ ↦ prior_asymm (List.pairwise_iff_forall_sublist.mp sorted ab) h.1)


theorem mono_insert_iff (hn : (l++x::r).Nodup)
    (hl : ∀ y ∈ l, prior d x y) (hr : ∀ y ∈ r, prior d x y) :
    Avoid (monoPat d) (l++x::r) ↔
      l.Pairwise (prior d) ∧ Avoid (monoPat d) (l++r) :=
  ⟨fun h ↦ ⟨left_sorted hn hl h,
    h.restrict ((List.Sublist.refl l).append ((List.Sublist.refl r).cons x))⟩,
    fun h ↦ insert_safe hr h.1 h.2⟩

lemma wait_bound {q : ℕ} (hl : ∀ y ∈ l, prior d x y) (hne : l ≠ [])
    (chain : ((l++x::r).take q).Pairwise (prior d)) : q ≤ l.length := by
  by_contra! big
  have cut : (l ++ [x]).Sublist ((l ++ x :: r).take q) := by
    rw [List.take_append, List.take_of_length_le big.le]
    exact (List.Sublist.refl l).append (List.singleton_sublist.mpr (by
      rw [show q-l.length = (q-l.length-1)+1 by omega]
      simp))

  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil l hne
  exact prior_asymm (hl y hy) ((List.pairwise_append.mp (chain.sublist cut)).2.2
    y hy x List.mem_cons_self)

end Lucky46
