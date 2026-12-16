From Stdlib Require Import Relations.
Require Import base PathToSubtree SimulationUtils lang.
Require Import  Symbolic_states HLPL_plus HLPL.
From stdpp Require Import list_relations fin_maps.

Local Open Scope hlpl_plus_scope.
Local Open Scope hlpl_scope.

Variant node_sim : HLPL.nodes -> HLPL_plus.nodes -> Prop :=
  | Sym_NBottom : node_sim nbot%hlpl nbot%hlpl_plus
  | Sym_NInt n : node_sim (HLPL.NInt n) (HLPL_plus.NInt n)
  | Sym_NBool b : node_sim (HLPL.NBool b) (HLPL_plus.NBool b)
  | Sym_NLoc l : node_sim (nloc(l))%hlpl (nloc(l))%hlpl_plus
  | Sym_NPtr l : node_sim (nptr(l))%hlpl (nptr(l))%hlpl_plus
.

Inductive value_sim : HLPL.value -> HLPL_plus.value -> Prop :=
  | Sym_VBottom : value_sim bot bot
  | Sym_VInt n : value_sim (HLPL.VInt n) (HLPL_plus.VInt n)
  | Sym_VBool b : value_sim (HLPL.VBool b) (HLPL_plus.VBool b)
  | Sym_VLoc l v w : value_sim v w -> value_sim (loc(l, v))%hlpl (loc(l, w))%hlpl_plus
  | Sym_VPtr l : value_sim (ptr(l))%hlpl (ptr(l))%hlpl_plus
.

Section ValueSimilar.
  Hint Constructors node_sim : core.
  Global Program Instance ValueSimilar_HLPL_plus_LLBC :
    ValueSimilar HLPL.value _ HLPL_plus.value _ :=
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
  HLPL_plus.eval_proj Sh perm proj pi pi' -> HLPL.eval_proj Sl proj pi pi'.
Proof.
  intros [ ].
  - get_node_similar.
  - get_node_similar. get_node_similar. eapply E_Deref_Ptr_Locs; eassumption.
Qed.

Lemma eval_place_stable Sl Sh perm p pi (Hsim : state_similar Sl Sh) :
  (Sh |-{p} p =>^{perm} pi)%hlpl_plus -> (Sl |-{p} p => pi)%hlpl.
Proof.
  intros ((vh & get_vh) & H). split.
  - specialize (Hsim (Acc_var (fst (fst p)))). rewrite get_vh in Hsim.
    inversion Hsim; subst. auto.
  - induction H.
    + constructor.
    + econstructor; eauto. eapply eval_proj_stable; eassumption.
    + destruct Heval_loc. get_node_similar. econstructor; [econstructor | ]; eassumption.
Qed.

Lemma copy_stable : forward_simulation value_similar value_similar (HLPL_plus.copy_val) (HLPL.copy_val).
Proof.
  intros ? ?. induction 1.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1. subst. execution_step; econstructor.
  - intros ?. inversion 1. subst. edestruct IHcopy_val as (? & ? & ?); eauto.
    execution_step. { econstructor. eassumption. } assumption.
Qed.

Lemma sim_is_loc n0 n1 : node_similar n0 n1 -> HLPL.is_loc n0 -> HLPL_plus.is_loc n1.
Proof. intros G K. destruct K. inversion G. constructor. Qed.
Lemma sim_is_bot n0 n1 : node_similar n0 n1 -> nbot%hlpl = n0 -> nbot%hlpl_plus = n1.
Proof. intros G <-. inversion G. reflexivity. Qed.
Lemma sim_is_loan_id l n0 n1 :
  node_similar n0 n1 -> HLPL.is_loc_id l n0 -> HLPL_plus.is_loan_id l n1.
Proof. destruct 1; intros [=->]; reflexivity. Qed.
Lemma sim_is_ptr l n0 n1 : node_similar n0 n1 -> (nptr(l))%hlpl = n0 -> (nptr(l))%hlpl_plus = n1.
Proof. intros G <-. inversion G. reflexivity. Qed.

Hint Resolve sim_is_loc : spath.
Hint Resolve sim_is_bot : spath.
Hint Resolve sim_is_loan_id : spath.
Hint Resolve sim_is_ptr : spath.

Lemma eval_operand_stable op :
  forward_simulation state_similar pair_similar (HLPL_plus.eval_operand op) (HLPL.eval_operand op).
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
  HLPL_plus.eval_binary_op op u1 v1 w1 -> value_similar u0 u1 -> value_similar v0 v1 ->
  exists w0, value_similar w0 w1 /\ HLPL.eval_binary_op op u0 v0 w0.
Proof. destruct 1; inversion 1; inversion 1; subst; eexists; split; constructor. Qed.

Lemma eval_rvalue_stable rv :
  forward_simulation state_similar pair_similar (HLPL_plus.eval_rvalue rv) (HLPL.eval_rvalue rv).
Proof.
  intros Sh vSh Heval Sl Hsim. destruct Heval.
  - apply eval_operand_stable in Heval_op. specialize (Heval_op _ Hsim).
    destruct Heval_op as ((? & ?) & ? & ?).
    execution_step. { constructor. eassumption. } assumption.
  - apply eval_operand_stable in eval_op_0. specialize (eval_op_0 _ Hsim).
    destruct eval_op_0 as ((? & ?) & (? & Hsim') & eval_op_0).
    apply eval_operand_stable in eval_op_1. specialize (eval_op_1 _ Hsim').
    destruct eval_op_1 as ((? & ?) & (? & ?) & eval_op_1).
    eapply eval_binary_op_stable in Hbinop; [ | eassumption..]. destruct Hbinop as (? & ? & ?).
    execution_step. { econstructor; eassumption. } split; assumption.
  - eapply eval_place_stable in Heval_place; [ | eassumption]. get_node_similar.
    execution_step. { eapply E_Pointer_Loc; eassumption. }
    split. { constructor. } { assumption. }
  - eapply eval_place_stable in Heval_place; [ | eassumption].
    execution_step. { apply E_Pointer_Fresh; autounfold with spath; eauto with spath. }
    split. { constructor. } { apply sset_sim; [assumption | ]. constructor. apply (sget_sim _ _ _ Hsim). }
Qed.

(* Note: this is weird. There should be a condition [not_contains_loc] is [store]. *)
Lemma store_stable p : forward_simulation pair_similar state_similar (HLPL_plus.store p) (HLPL.store p).
Proof.
  intros ? ? Hstore (v & S) Hsim. destruct Hstore, Hsim.
  eapply eval_place_stable in eval_p; [ | eassumption].
  execution_step. { constructor; eauto with spath. } apply add_anon_sim; auto with spath.
Qed.

Lemma reorg_stable : forward_simulation state_similar state_similar HLPL_plus.reorg HLPL.reorg.
Proof.
  intros ? ? Hreorg S Hsim. destruct Hreorg.
  - get_node_similar.
  - get_node_similar.
    execution_step. { eapply Reorg_End_Ptr. eassumption. }
    apply sset_sim. { assumption. } { constructor. }
  - get_node_similar.
    execution_step. { eapply Reorg_End_Loc; eauto with spath. } auto with spath.
Qed.

Lemma reorgs_stable : forward_simulation state_similar state_similar HLPL_plus.reorg^* HLPL.reorg^*.
Proof.
  intros ? ? Hreorg.
  induction Hreorg as [ | ? ? ? IH Hreorg%reorg_stable] using clos_refl_trans_ind_left.
  - intros ? ?. eexists. split; [eassumption | reflexivity].
  - intros ? (? & Hsim & ?)%IH. specialize (Hreorg _ Hsim). destruct Hreorg as (? & ? & ?).
    eexists. split; [eassumption | ]. etransitivity; [ | constructor]; eassumption.
Qed.

Variant result_sim :
  option (flow_token * HLPL.state) -> option (flow_token * HLPL_plus.state) -> Prop :=
  | Le_Termination r Sl Sh : state_similar Sl Sh -> result_sim (Some (r, Sl)) (Some (r, Sh))
  | Le_Interruption : result_sim None None
.

(*
Lemma eval_stmt_stable n s :
  forward_simulation state_similar result_sim (HLPL_plus.eval_stmt n s) (HLPL.eval_stmt n s).
Abort.
 *)
