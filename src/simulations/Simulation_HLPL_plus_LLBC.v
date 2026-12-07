From Stdlib Require Import Relations.
Require Import base PathToSubtree SimulationUtils lang.
Require Import  Symbolic_states LLBC HLPL_plus Simulation_HLPL_plus.
From stdpp Require Import list_relations fin_maps.

Local Open Scope hlpl_plus_scope.

Variant node_sim : HLPL_plus.nodes -> LLBC.nodes -> Prop :=
  | Sym_NBottom : node_sim nbot%hlpl_plus nbot%llbc
  | Sym_NInt n : node_sim (HLPL_plus.NInt n) (LLBC.NInt n)
  | Sym_NBool b : node_sim (HLPL_plus.NBool b) (LLBC.NBool b)
  | Sym_NMutLoan l : node_sim (nloan^m(l))%hlpl_plus (nloan^m(l))%llbc
  | Sym_NMutBorrow l : node_sim (nborrow^m(l))%hlpl_plus (nborrow^m(l))%llbc
.

Inductive value_sim : HLPL_plus.value -> LLBC.value -> Prop :=
  | Sym_VBottom : value_sim bot bot
  | Sym_VInt n : value_sim (HLPL_plus.VInt n) (LLBC.VInt n)
  | Sym_VBool b : value_sim (HLPL_plus.VBool b) (LLBC.VBool b)
  | Sym_VMutLoan l : value_sim (loan^m(l))%hlpl_plus (loan^m(l))%llbc
  | Sym_VMutBorrow l v w :
      value_sim v w -> value_sim (borrow^m(l, v))%hlpl_plus (borrow^m(l, w))%llbc
.

Section ValueSimilar.
  Hint Constructors node_sim : core.
  Global Program Instance ValueSimilar_HLPL_plus_LLBC :
    ValueSimilar HLPL_plus.value _ LLBC.value _ :=
  {|
    node_similar := node_sim;
    value_similar := value_sim;
  |}.
  Next Obligation.
    intros vl vh. split.
    - induction 1; split; cbn; auto.
    - intros (H & G). destruct vl; destruct vh; inversion H; subst; constructor.
      apply Forall2_cons_1 in G. destruct G as (? & _). assumption.
  Qed.
  Next Obligation. constructor. Qed.
End ValueSimilar.

Lemma eval_proj_stable Sl Sh perm proj pi pi' (Hsim : state_similar Sl Sh) :
  LLBC.eval_proj Sh perm proj pi pi' -> HLPL_plus.eval_proj Sl perm proj pi pi'.
Proof.
  intros [ ].
  - get_node_similar. econstructor; eauto.
Qed.

Lemma eval_place_stable Sl Sh perm p pi (Hsim : state_similar Sl Sh) :
  (Sh |-{p} p =>^{perm} pi)%llbc -> (Sl |-{p} p =>^{perm} pi)%hlpl_plus.
Proof.
  intros ((vh & get_vh) & H). split.
  - specialize (Hsim (Acc_var (fst (fst p)))). rewrite get_vh in Hsim.
    inversion Hsim; subst. auto.
  - induction H; econstructor; eauto. eapply eval_proj_stable; eassumption.
Qed.

Lemma copy_stable : forward_simulation value_similar value_similar (LLBC.copy_val) (HLPL_plus.copy_val).
Proof.
  intros ? ?. induction 1.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1. subst. execution_step; econstructor.
Qed.

Lemma sim_is_loan n0 n1 : node_similar n0 n1 -> HLPL_plus.is_loan n0 -> LLBC.is_loan n1.
Proof. intros G K. destruct K. inversion G. constructor. Qed.
Lemma sim_is_bot n0 n1 : node_similar n0 n1 -> nbot%hlpl_plus = n0 -> nbot%llbc = n1.
Proof. intros G <-. inversion G. reflexivity. Qed.
Lemma sim_is_loan_id l n0 n1 :
  node_similar n0 n1 -> HLPL_plus.is_loan_id l n0 -> LLBC.is_loan_id l n1.
Proof. destruct 1; intros [=->]; reflexivity. Qed.
Lemma sim_is_mut_borrow_r n0 n1 :
  node_similar n0 n1 -> LLBC.is_mut_borrow n1 -> HLPL_plus.is_mut_borrow n0.
Proof. intros G K. destruct K. inversion G. constructor. Qed.
Lemma sim_is_mut_borrow_l n0 n1 :
  node_similar n0 n1 -> HLPL_plus.is_mut_borrow n0 -> LLBC.is_mut_borrow n1.
Proof. intros G K. destruct K. inversion G. constructor. Qed.

Hint Resolve sim_is_loan : spath.
Hint Resolve sim_is_bot : spath.
Hint Resolve sim_is_loan_id : spath.
Hint Resolve sim_is_mut_borrow_r : spath.
Hint Resolve sim_is_mut_borrow_l : spath.

Lemma LLBC_no_loc vl vh : value_similar vl vh -> not_value_contains is_loc vl.
Proof.
  intros Hsim p _ get_loc. apply (vget_sim _ _ p), value_similar_spec in Hsim.
  destruct Hsim as (Hsim & _). inversion get_loc; inversion Hsim; congruence.
Qed.
Hint Resolve LLBC_no_loc : spath.

Lemma eval_operand_stable op :
  forward_simulation state_similar pair_similar (LLBC.eval_operand op) (HLPL_plus.eval_operand op).
Proof.
  intros Sh vSh Heval Sl Hsim. destruct Heval.
  - execution_step. { constructor. } split; [constructor | assumption].
  - execution_step. { constructor. } split; [constructor | assumption].
  - eapply eval_place_stable in Heval_place; [ | eassumption]. apply copy_stable in Hcopy_val.
    edestruct Hcopy_val as (? & ? & ?). { eauto with spath. }
    execution_step. { econstructor; eassumption. } split; assumption.
  - eapply eval_place_stable in Heval_place; [ | eassumption].
    execution_step. { econstructor; autounfold with spath; eauto with spath. }
    split; auto with spath.
Qed.

Lemma eval_binary_op_stable op u0 u1 v0 v1 w1 :
  LLBC.eval_binary_op op u1 v1 w1 -> value_similar u0 u1 -> value_similar v0 v1 ->
  exists w0, value_similar w0 w1 /\ HLPL_plus.eval_binary_op op u0 v0 w0.
Proof. destruct 1; inversion 1; inversion 1; subst; eexists; split; constructor. Qed.

Definition le_val_state := chain (le_val_state_base^*) pair_similar.

Lemma le_similar vSl v'h S'h vSh :
  pair_similar (v'h, S'h) vSh -> le_val_state_base^* vSl (v'h, S'h) -> le_val_state vSl vSh.
Proof. exists (v'h, S'h). split; assumption. Qed.

(** For a mutable reference << &mut p >>, [p] is evaluated in mode [Mut] in LLBC, whereas any
   reference is evaluated in mode [Imm] is HLPL+. *)
Lemma eval_place_imm S k p pi : S |-{p} p =>^{k} pi -> S |-{p} p =>^{Imm} pi.
Proof.
  intros (? & Heval_path). split; [assumption | ]. induction Heval_path.
  - constructor.
  - eapply E_Path_Proj; [ | eassumption]. destruct Heval_proj.
    + eapply E_Deref_MutBorrow; [discriminate | eassumption].
    + eapply E_Deref_Ptr_Loc; [discriminate | eassumption..].
  - eapply E_Path_Loc; [ | eassumption]. destruct Heval_loc.
    + econstructor; [discriminate | eassumption].
Qed.

(* Note: this is not a stability lemma. Rename. *)
Lemma eval_rvalue_stable rv :
  forward_simulation state_similar le_val_state (LLBC.eval_rvalue rv) (HLPL_plus.eval_rvalue rv).
Proof.
  intros Sh vSh Heval Sl Hsim. destruct Heval.
  - apply eval_operand_stable in Heval_op. specialize (Heval_op _ Hsim).
    destruct Heval_op as ((? & ?) & ? & ?).
    execution_step. { constructor. eassumption. }
    eapply le_similar. { eassumption. } reflexivity.
  - apply eval_operand_stable in eval_op_0. specialize (eval_op_0 _ Hsim).
    destruct eval_op_0 as ((? & ?) & (? & Hsim') & eval_op_0).
    apply eval_operand_stable in eval_op_1. specialize (eval_op_1 _ Hsim').
    destruct eval_op_1 as ((? & ?) & (? & ?) & eval_op_1).
    eapply eval_binary_op_stable in Hbinop; [ | eassumption..]. destruct Hbinop as (? & ? & ?).
    execution_step. { econstructor; eassumption. }
    eapply le_similar. { split; eassumption. } reflexivity.
  - eapply eval_place_stable, eval_place_imm in Heval_place; [ | eassumption].
    execution_step. { apply E_Pointer_Fresh; autounfold with spath; eauto with spath. }
    eapply le_similar.
    { split; [ | eauto with spath]. constructor. exact (sget_sim _ _ _ Hsim). }
    eapply le_step_right.
    { apply Le_MutBorrow_To_Ptr_Val with (vp_borrow := []) (sp_loan := pi);
        autorewrite with spath; reflexivity. }
    autorewrite with spath. reflexivity.
Qed.

Lemma LLBC_no_outer_loc vl vh : value_similar vl vh -> not_contains_outer_loc vl.
Proof.
  intros Hsim p _ get_loc. apply (vget_sim _ _ p), value_similar_spec in Hsim.
  destruct Hsim as (Hsim & _). inversion get_loc; inversion Hsim; congruence.
Qed.
Hint Resolve LLBC_no_outer_loc : spath.

Lemma store_stable p : forward_simulation pair_similar state_similar (LLBC.store p) (HLPL_plus.store p).
Proof.
  intros ? ? Hstore (v & S) Hsim. destruct Hstore, Hsim.
  eapply eval_place_stable in eval_p; [ | eassumption].
  execution_step. { constructor; eauto with spath. } apply add_anon_sim; auto with spath.
Qed.

Lemma reorg_stable : forward_simulation state_similar state_similar LLBC.reorg HLPL_plus.reorg.
Proof.
  intros ? ? Hreorg S Hsim. destruct Hreorg.
  - get_node_similar. get_node_similar.
    execution_step. { eapply Reorg_End_MutBorrow; eauto with spath. }
    auto with spath.
Qed.

Lemma reorgs_stable : forward_simulation state_similar state_similar LLBC.reorg^* HLPL_plus.reorg^*.
Proof.
  intros ? ? Hreorg.
  induction Hreorg as [ | ? ? ? IH Hreorg%reorg_stable] using clos_refl_trans_ind_left.
  - intros ? ?. eexists. split; [eassumption | reflexivity].
  - intros ? (? & Hsim & ?)%IH. specialize (Hreorg _ Hsim). destruct Hreorg as (? & ? & ?).
    eexists. split; [eassumption | ]. etransitivity; [ | constructor]; eassumption.
Qed.

Record well_formed (S : LLBC.state) : Prop := {
  at_most_one_mut_borrow l : at_most_one_node (nborrow^m(l))%llbc S;
  at_most_one_mut_loan l : at_most_one_node (nloan^m(l))%llbc S;
}.

Record well_formed_alt (S : LLBC.state) l : Prop := {
  at_most_one_mut_borrow_alt : scount (nborrow^m(l))%llbc S <= 1;
  no_mut_loan_alt : scount (nloan^m(l))%llbc S <= 1;
}.

Lemma well_formedness_equiv S : well_formed S <-> forall l, well_formed_alt S l.
Proof.
  split.
  - intros WF l. destruct WF. split.
    + rewrite<- decide_at_most_one_node; easy.
    + rewrite<- decide_at_most_one_node; easy.
  - intros WF. split; intros l; destruct (WF l).
    + apply decide_at_most_one_node; [discriminate | ]. assumption.
    + apply decide_at_most_one_node; [discriminate | ]. assumption.
Qed.

Lemma vweight_mut_loan weight l :
  vweight weight (loan^m(l))%llbc = weight (nloan^m(l))%llbc.
Proof. reflexivity. Qed.
Lemma vweight_mut_borrow weight l v :
  vweight weight (borrow^m(l, v))%llbc = weight (nborrow^m(l))%llbc + vweight weight v.
Proof. reflexivity. Qed.
Lemma vweight_int weight n : vweight weight (LLBC.VInt n) = weight (LLBC.NInt n).
Proof. reflexivity. Qed.
Lemma vweight_bool weight b :
  vweight weight (LLBC.VBool b) = weight (LLBC.NBool b).
Proof. reflexivity. Qed.
Lemma vweight_bot weight : vweight weight bot = weight nbot%llbc.
Proof. reflexivity. Qed.

Hint Rewrite vweight_mut_loan : weight.
Hint Rewrite vweight_mut_borrow : weight.
Hint Rewrite vweight_int : weight.
Hint Rewrite vweight_bool : weight.
Hint Rewrite vweight_bot : weight.

Variant well_formed_state_value : LLBC.value * LLBC.state -> Prop :=
  | WF_vS v S (WF : forall a, fresh_anon S a -> well_formed (S,, a |-> v)) :
      well_formed_state_value (v, S).

Variant well_formed_alt_state_value : LLBC.value * LLBC.state -> loan_id -> Prop :=
  | WF_alt_vS v S l (WF : forall a, fresh_anon S a -> well_formed_alt (S,, a |-> v) l) :
      well_formed_alt_state_value (v, S) l.

Lemma well_formedness_state_value_equiv vS :
  well_formed_state_value vS <-> forall l, well_formed_alt_state_value vS l.
Proof.
  split.
  - intros []. setoid_rewrite well_formedness_equiv in WF. constructor. auto.
  - intros H. destruct vS. constructor. intros ? ?. rewrite well_formedness_equiv.
    intros l. specialize (H l). inversion H. auto.
Qed.

Lemma similarity_preserves_wf Sl Sh :
  well_formed Sh -> state_similar Sl Sh -> Simulation_HLPL_plus.well_formed Sl.
Proof.
  intros [? ?] Hsim. split.
  - intros ?. eapply at_most_one_node_sim_r.
    + eassumption.
    + inversion 1. reflexivity.
    + auto.
  - intros ?. eapply at_most_one_node_sim_r.
    + eassumption.
    + inversion 1. reflexivity.
    + auto.
  - intros l _ _ p _ G. apply (sget_sim _ _ p) in Hsim.
    rewrite value_similar_spec, <-G in Hsim. destruct Hsim as (Hsim & _). inversion Hsim.
  - intros l _ _ p _ G. apply (sget_sim _ _ p) in Hsim.
    rewrite value_similar_spec, <-G in Hsim. destruct Hsim as (Hsim & _). inversion Hsim.
Qed.

Lemma copy_preserves_well_formedness S p v w :
  LLBC.copy_val v w -> S.[p] = v -> well_formed S -> well_formed_state_value (w, S).
Proof.
  rewrite well_formedness_equiv, well_formedness_state_value_equiv.
  intros eval_copy get_S_p WF. revert p get_S_p.
  induction eval_copy; intros p get_S_p l0; constructor; intros a.
  + specialize (WF l0). destruct WF. split; weight_inequality.
  + specialize (WF l0). destruct WF. split; weight_inequality.
Qed.

Lemma eval_operand_preserves_well_formedness op S vS :
  (S |-{op} op => vS)%llbc -> well_formed S -> well_formed_state_value vS.
Proof.
  intros eval_op WF. destruct eval_op. (* TODO: induction here *)
  - constructor. intros ? ?. rewrite well_formedness_equiv in *.
    intros l. specialize (WF l). destruct WF. split; weight_inequality.
  - constructor. intros ? ?. rewrite well_formedness_equiv in *.
    intros l. specialize (WF l). destruct WF. split; weight_inequality.
  - eauto using copy_preserves_well_formedness.
  - constructor. intros ? ?. rewrite well_formedness_equiv in *.
    intros l. specialize (WF l). destruct WF. split; weight_inequality.
Qed.

Lemma well_formed_state_value_implies_well_formed_state v S :
  well_formed_state_value (v, S) -> well_formed S.
Proof.
  rewrite well_formedness_state_value_equiv, well_formedness_equiv.
  intros WF l.
  specialize (WF l). inversion WF as [? ? ? WF'].
  destruct (exists_fresh_anon S) as (a & a_fresh).
  destruct (WF' a a_fresh). autorewrite with weight in * |-.
  split; weight_inequality.
Qed.

Corollary eval_operand_preserves_well_formedness' op S v S' :
  (S |-{op} op => (v, S'))%llbc -> well_formed S -> well_formed S'.
Proof.
  intros eval_op WF. eapply eval_operand_preserves_well_formedness in WF; [ | eassumption].
  eapply well_formed_state_value_implies_well_formed_state. eassumption.
Qed.

Lemma rvalue_preserves_well_formedness rv S vS :
  (S |-{rv} rv => vS)%llbc -> well_formed S -> well_formed_state_value vS.
Proof.
  intros eval_rv WF. destruct eval_rv.
  - eauto using eval_operand_preserves_well_formedness.
  - apply eval_operand_preserves_well_formedness' in eval_op_0; [ | assumption].
    apply eval_operand_preserves_well_formedness' in eval_op_1; [ | assumption].
    constructor. intros ? ?. rewrite well_formedness_equiv in *.
    intros l0. specialize (eval_op_1 l0). destruct eval_op_1.
    destruct Hbinop; split; weight_inequality.
  - apply LLBC.eval_place_valid in Heval_place.
    assert (scount (nloan^m(l))%llbc S = 0).
    { eapply not_state_contains_implies_weight_zero; [ | eassumption].
      intros ? <-%indicator_non_zero. constructor. }
    assert (scount (nborrow^m(l))%llbc S = 0).
    { eapply not_state_contains_implies_weight_zero; [ | eassumption].
      intros ? <-%indicator_non_zero. constructor. }
    constructor. intros ? ?. rewrite well_formedness_equiv in *.
    intros l0. specialize (WF l0). destruct WF. split.
    + destruct (decide (l = l0)) as [<- | ]; weight_inequality.
    + destruct (decide (l = l0)) as [<- | ]; weight_inequality.
Qed.

Lemma store_preserves_well_formedness p vS S' :
  LLBC.store p vS S' -> well_formed_state_value vS -> well_formed S'.
Proof.
  rewrite well_formedness_equiv, well_formedness_state_value_equiv.
  intros Hstore WF l. destruct Hstore.
  specialize (WF l). inversion WF as [? ? ? WF']. destruct (WF' a fresh_a).
  autorewrite with weight in * |-.
  split; weight_inequality.
Qed.

Lemma reorg_preserves_well_formedness S S' :
  LLBC.reorg S S' -> well_formed S -> well_formed S'.
Proof.
  rewrite !well_formedness_equiv. intros Hreorg WF l. specialize (WF l). destruct WF.
  destruct Hreorg.
  - split; weight_inequality.
Qed.

Corollary reorgs_preserve_well_formedness S S' :
  LLBC.reorg^* S S' -> well_formed S -> well_formed S'.
Proof. intro Hreorg. induction Hreorg; eauto using reorg_preserves_well_formedness. Qed.

Lemma eval_stmt_preserves_well_formedness n S s R :
  (S |-{stmt} s ~>{n} R)%llbc -> forall r S', R = Some (r, S') -> well_formed S -> well_formed S'.
Proof.
  induction 1; try congruence; eauto.
  - intros ? ? [=<- <-] ?. eapply store_preserves_well_formedness; [eassumption | ].
    eapply rvalue_preserves_well_formedness; eassumption.
  - intros r S'' -> ?.
    apply eval_operand_preserves_well_formedness in eval_cond; [ | assumption].
    apply well_formed_state_value_implies_well_formed_state in eval_cond. eauto.
  - intros r S'' -> ?.
    apply eval_operand_preserves_well_formedness in eval_cond; [ | assumption].
    apply well_formed_state_value_implies_well_formed_state in eval_cond. eauto.
  - intros r S -> ?. eauto using reorgs_preserve_well_formedness.
  - intros ? ? [=<- <-]. eauto.
Qed.

Definition le_state := chain (le_val_state_base^*) pair_similar.

Variant le_result :
  option (flow_token * HLPL_plus.state) -> option (flow_token * LLBC.state) -> Prop :=
  | Le_Termination r Sl S'h Sh :
      le_base^* Sl S'h -> state_similar S'h Sh -> le_result (Some (r, Sl)) (Some (r, Sh))
  | Le_Interruption : le_result None None
.

Lemma le_result_similar r Sl Sh : state_similar Sl Sh -> le_result (Some (r, Sl)) (Some (r, Sh)).
Proof. econstructor; [reflexivity | eassumption]. Qed.

Lemma invert_le_result Rl r Sh (H : le_result Rl (Some (r, Sh))) :
  exists Sl S'h, Rl = Some (r, Sl) /\ le_base^* Sl S'h /\ state_similar S'h Sh.
Proof. inversion H. subst. eauto. Qed.

(* TODO: delete *)
Lemma le_preserves_wf_r Sl Sh :
  le_base^* Sl Sh -> Simulation_HLPL_plus.well_formed Sh -> Simulation_HLPL_plus.well_formed Sl.
Proof. induction 1; auto. intros ?. eapply le_base_preserves_wf_r; eassumption. Qed.

Lemma chain_le_HLPL_plus_le_result Rl R'h Rh :
  Simulation_HLPL_plus.le_result Rl R'h -> le_result R'h Rh -> le_result Rl Rh.
Proof. intros [ ]; auto. inversion 1; subst. econstructor; [etransitivity | ]; eassumption. Qed.

(* TODO: name *)
Lemma stmt_preserves_le_result n s :
  well_formed_forward_simulation_r well_formed
    state_similar le_result (LLBC.eval_stmt n s) (HLPL_plus.eval_stmt n s).
Proof.
  intros Sr Sr' WF_Sr Heval Sl Hsim. revert Sl Hsim. induction Heval; intros Sl Hsim.
  - execution_step. { constructor. } constructor.
  - execution_step. { constructor. } apply le_result_similar. assumption.
  - execution_step. { constructor. } apply le_result_similar. assumption.
  - execution_step. { constructor. } apply le_result_similar. assumption.
  - execution_step. { constructor. } apply le_result_similar. assumption.
  - specialize (IHHeval1 WF_Sr _ Hsim).
    destruct IHHeval1 as (S1_l & Hle1%invert_le_result & ?). destruct Hle1 as (S1l & S'1 & -> & Hle1 & Hsim1).
    eapply eval_stmt_preserves_well_formedness in WF_Sr; eauto.
    specialize (IHHeval2 WF_Sr _ Hsim1). destruct IHHeval2 as (Rm & Hle2 & Heval_2).
    eapply similarity_preserves_wf in WF_Sr; eauto.
    edestruct (stmt_preserves_HLPL_plus_rel _ _ _ _ WF_Sr Heval_2 _ Hle1) as (? & ? & ?).
    execution_step. { eapply E_Seq_Unit; eassumption. }
    eapply chain_le_HLPL_plus_le_result; eassumption.
  - specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (S1_l & Hle1%invert_le_result & ?).
    destruct Hle1 as (S1l & S'1 & -> & Hle1 & Hsim1).
    execution_step. { apply E_Seq_Propagate; eassumption. }
    econstructor; eassumption.
  - specialize (IHHeval WF_Sr _ Hsim).
    destruct IHHeval as (S1_l & Hle1 & ?). inversion Hle1. subst.
    execution_step. { apply E_Seq_Interrupt. assumption. } constructor.
  - eapply eval_rvalue_stable in Hsim; [ | exact eval_rv].
    destruct Hsim as (vSl & (vS'h & Hle & Hsim) & ?).
    apply store_stable in Hstore. specialize (Hstore _ Hsim).
    destruct Hstore as (? & ? & Hstore).
    apply store_preserves_HLPL_plus_rel in Hstore. edestruct Hstore as (? & ? & ?); eauto.
    execution_step; econstructor; eassumption.
  - eapply eval_operand_stable in Hsim; eauto.
    destruct Hsim as ((? & ?) & (cond_sim & Hsim) & ?). inversion cond_sim; subst.
    eapply eval_operand_preserves_well_formedness' in WF_Sr; eauto.
    specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (? & ? & ?).
    execution_step. { eapply E_IfThenElse_T; eassumption. } assumption.
  - eapply eval_operand_stable in Hsim; eauto.
    destruct Hsim as ((? & ?) & (cond_sim & Hsim) & ?). inversion cond_sim; subst.
    eapply eval_operand_preserves_well_formedness' in WF_Sr; eauto.
    specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (? & ? & ?).
    execution_step. { eapply E_IfThenElse_F; eassumption. } assumption.
  - eapply reorgs_stable in Hsim; eauto. destruct Hsim as (? & Hsim & ?).
    eapply reorgs_preserve_well_formedness in WF_Sr; eauto.
    specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (? & ? & ?).
    execution_step. { eapply E_Reorg; eassumption. } assumption.
  - specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (? & Hle%invert_le_result & ?).
    destruct Hle as (? & ? & -> & ? & ?).
    execution_step. { eapply E_Loop_Stop; eassumption. } econstructor; eassumption.
  - specialize (IHHeval WF_Sr _ Hsim). destruct IHHeval as (? & Hle & ?). inversion Hle. subst.
    execution_step. { apply E_Loop_Interrupt. assumption. } constructor.
  - specialize (IHHeval1 WF_Sr _ Hsim). destruct IHHeval1 as (? & Hle1%invert_le_result & ?).
    destruct Hle1 as (? & ? & -> & Hle1 & Hsim1).
    eapply eval_stmt_preserves_well_formedness in WF_Sr; eauto.
    specialize (IHHeval2 WF_Sr _ Hsim1). destruct IHHeval2 as (? & ? & Heval2l).
    eapply similarity_preserves_wf in WF_Sr; eauto.
    pose proof (stmt_preserves_HLPL_plus_rel _ _ _ _ WF_Sr Heval2l _ Hle1) as (? & ? & ?).
    execution_step. { eapply E_Loop_Continue; eassumption. }
    eapply chain_le_HLPL_plus_le_result; eassumption.
Qed.
