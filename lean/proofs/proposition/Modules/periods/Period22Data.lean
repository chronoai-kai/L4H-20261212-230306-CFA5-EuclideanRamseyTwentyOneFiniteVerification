import TableIntervals

def accepted22 : List (ℕ × ℤ) :=
  [(2,9976824000),
  (3,11174042880),
  (107,11174042880),
  (108,9976824000)]

def rejected22_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,46558512000),
  (4,29797447680),
  (5,19787367600),
  (6,21882500640),
  (7,40971490560),
  (8,12105213120),
  (9,9311702400),
  (10,2327925600),
  (11,0),
  (12,3724680960),
  (13,8975446480),
  (14,37246809600),
  (15,22473435600),
  (16,2327925600),
  (17,23279256000),
  (18,1396755360),
  (19,9472866480),
  (20,0),
  (21,20485745280)]

def rejected22_1 : List (ℕ × ℤ) :=
  [(22,5121436320),
  (23,3841077240),
  (24,1862340480),
  (25,37246809600),
  (26,2327925600),
  (27,27935107200),
  (28,10708457760),
  (29,1163962800),
  (30,2327925600),
  (31,9311702400),
  (32,12105213120),
  (33,2560718160),
  (34,20951330400),
  (35,41902660800),
  (36,28866277440),
  (37,6983776800),
  (38,19088989920),
  (39,15829894080),
  (40,0),
  (41,13967553600)]

def rejected22_2 : List (ℕ × ℤ) :=
  [(42,34918884000),
  (43,13734761040),
  (44,0),
  (45,5819814000),
  (46,16295479200),
  (47,4423058640),
  (48,21416915520),
  (49,5121436320),
  (50,2327925600),
  (51,3026303280),
  (52,9622092480),
  (53,32590958400),
  (54,30263032800),
  (55,0),
  (56,46558512000),
  (57,39574735200),
  (58,7294166880),
  (59,18856197360),
  (60,0),
  (61,3259095840)]

def rejected22_3 : List (ℕ × ℤ) :=
  [(62,4190266080),
  (63,6750984240),
  (64,9311702400),
  (65,10475665200),
  (66,5121436320),
  (67,11872420560),
  (68,41902660800),
  (69,11639628000),
  (70,2327925600),
  (71,9777287520),
  (72,6518191680),
  (73,1396755360),
  (74,31194203040),
  (75,34918884000),
  (76,4655851200),
  (77,2560718160),
  (78,13501968480),
  (79,1862340480),
  (80,0),
  (81,232792560)]

def rejected22_4 : List (ℕ × ℤ) :=
  [(82,14898723840),
  (83,48886437600),
  (84,1862340480),
  (85,39574735200),
  (86,23744841120),
  (87,17343045720),
  (88,0),
  (89,5121436320),
  (90,2327925600),
  (91,7144940880),
  (92,24210426240),
  (93,2327925600),
  (94,8380532160),
  (95,3133746000),
  (96,39574735200),
  (97,1991669680),
  (98,4655851200),
  (99,0),
  (100,0),
  (101,16295479200)]

def rejected22_5 : List (ℕ × ℤ) :=
  [(102,9777287520),
  (103,29331862560),
  (104,931170240),
  (105,1163962800),
  (106,41437075680),
  (109,30263032800)]

def rejected22 : List (ℕ × ℤ) := rejected22_0 ++ rejected22_1 ++ rejected22_2 ++ rejected22_3 ++ rejected22_4 ++ rejected22_5

theorem checked_keys_22 : (accepted22.map Prod.fst).toFinset ∪
    (rejected22.map Prod.fst).toFinset = Finset.range (5*22) := by
  decide +kernel

theorem period_card_22 : (tablePeriodIntervals 22 accepted22).card = 4 := by
  decide +kernel

theorem admissible_22 : ∀ entry ∈ accepted22, tableEntryAdmissible 22 entry := by
  intro entry member
  simp only [accepted22, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 22 rejected22_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 22 rejected22_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 22 rejected22_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 22 rejected22_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 22 rejected22_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 22 rejected22_5 = true := by
  decide +kernel

theorem checked_rejections_22 : ∀ entry ∈ rejected22,
    (((22-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((22 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 22 (by decide)
  simp only [rejected22, rejectionChecks_append,
    show (rejectionChecks 22 rejected22_0) = true from rejection_0, show (rejectionChecks 22 rejected22_1) = true from rejection_1, show (rejectionChecks 22 rejected22_2) = true from rejection_2, show (rejectionChecks 22 rejected22_3) = true from rejection_3, show (rejectionChecks 22 rejected22_4) = true from rejection_4, show (rejectionChecks 22 rejected22_5) = true from rejection_5, Bool.and_true]
