import TableIntervals

def accepted32 : List (ℕ × ℤ) :=
  [(3,15610795200),
  (4,15962918400),
  (6,15829894080),
  (154,15829894080),
  (156,15962918400),
  (157,15610795200)]

def rejected32_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,69837768000),
  (2,65181916800),
  (5,13967553600),
  (7,20201221040),
  (8,0),
  (9,30495825360),
  (10,0),
  (11,60526065600),
  (12,15829894080),
  (13,13967553600),
  (14,39109150080),
  (15,28675810800),
  (16,0),
  (17,26072766720),
  (18,3259095840),
  (19,51679948320),
  (20,0),
  (21,51214363200),
  (22,32053744800)]

def rejected32_1 : List (ℕ × ℤ) :=
  [(23,4655851200),
  (24,19626203520),
  (25,32590958400),
  (26,2793510720),
  (27,60526065600),
  (28,4317243840),
  (29,47849452560),
  (30,0),
  (31,28083247920),
  (32,7449361920),
  (33,23124060960),
  (34,2972581920),
  (35,2327925600),
  (36,6518191680),
  (37,1030938480),
  (38,2327925600),
  (39,41902660800),
  (40,0),
  (41,14433138720),
  (42,27935107200)]

def rejected32_2 : List (ℕ × ℤ) :=
  [(43,19540881360),
  (44,48674808000),
  (45,13967553600),
  (46,20020160160),
  (47,25341132960),
  (48,3724680960),
  (49,32590958400),
  (50,0),
  (51,60526065600),
  (52,43765001280),
  (53,38876357520),
  (54,9311702400),
  (55,28464181200),
  (56,4909806720),
  (57,21882500640),
  (58,14009879520),
  (59,5121436320),
  (60,0),
  (61,51214363200),
  (62,23744841120)]

def rejected32_3 : List (ℕ × ℤ) :=
  [(63,4655851200),
  (64,0),
  (65,10475665200),
  (66,2483120640),
  (67,23279256000),
  (68,8380532160),
  (69,3724680960),
  (70,0),
  (71,465585120),
  (72,26693546880),
  (73,16231990320),
  (74,5121436320),
  (75,20951330400),
  (76,11174042880),
  (77,47955267360),
  (78,8380532160),
  (79,41902660800),
  (80,0),
  (81,69837768000),
  (82,27003936960)]

def rejected32_4 : List (ℕ × ℤ) :=
  [(83,57266969760),
  (84,11174042880),
  (85,11639628000),
  (86,26538351840),
  (87,21014819280),
  (88,10553262720),
  (89,3724680960),
  (90,0),
  (91,1396755360),
  (92,8380532160),
  (93,13967553600),
  (94,27624717120),
  (95,26771144400),
  (96,7449361920),
  (97,3259095840),
  (98,13501968480),
  (99,60526065600),
  (100,0),
  (101,32125373280),
  (102,23236930080)]

def rejected32_5 : List (ℕ × ℤ) :=
  [(103,15364308960),
  (104,16083849600),
  (105,8782628400),
  (106,2793510720),
  (107,48188059920),
  (108,43765001280),
  (109,51214363200),
  (110,0),
  (111,4655851200),
  (112,3724680960),
  (113,11905676640),
  (114,17226649440),
  (115,2327925600),
  (116,48674808000),
  (117,10229178960),
  (118,9311702400),
  (119,22813670880),
  (120,0),
  (121,69837768000),
  (122,3259095840)]

def rejected32_6 : List (ℕ × ℤ) :=
  [(123,10342640880),
  (124,6518191680),
  (125,9311702400),
  (126,7270290720),
  (127,10553262720),
  (128,0),
  (129,9163561680),
  (130,0),
  (131,57161154960),
  (132,4317243840),
  (133,51214363200),
  (134,34453298880),
  (135,4655851200),
  (136,17620606080),
  (137,11174042880),
  (138,5193064800),
  (139,60526065600),
  (140,0),
  (141,42368245920),
  (142,33987713760)]

def rejected32_7 : List (ℕ × ℤ) :=
  [(143,11174042880),
  (144,0),
  (145,8570998800),
  (146,57732554880),
  (147,23279256000),
  (148,15829894080),
  (149,51214363200),
  (150,0),
  (151,2560718160),
  (152,0),
  (153,10527396880),
  (155,23279256000),
  (158,46558512000),
  (159,41902660800)]

def rejected32 : List (ℕ × ℤ) := rejected32_0 ++ rejected32_1 ++ rejected32_2 ++ rejected32_3 ++ rejected32_4 ++ rejected32_5 ++ rejected32_6 ++ rejected32_7

theorem checked_keys_32 : (accepted32.map Prod.fst).toFinset ∪
    (rejected32.map Prod.fst).toFinset = Finset.range (5*32) := by
  decide +kernel

theorem period_card_32 : (tablePeriodIntervals 32 accepted32).card = 6 := by
  decide +kernel

theorem admissible_32 : ∀ entry ∈ accepted32, tableEntryAdmissible 32 entry := by
  intro entry member
  simp only [accepted32, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 32 rejected32_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 32 rejected32_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 32 rejected32_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 32 rejected32_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 32 rejected32_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 32 rejected32_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 32 rejected32_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 32 rejected32_7 = true := by
  decide +kernel

theorem checked_rejections_32 : ∀ entry ∈ rejected32,
    (((32-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((32 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 32 (by decide)
  simp only [rejected32, rejectionChecks_append,
    show (rejectionChecks 32 rejected32_0) = true from rejection_0, show (rejectionChecks 32 rejected32_1) = true from rejection_1, show (rejectionChecks 32 rejected32_2) = true from rejection_2, show (rejectionChecks 32 rejected32_3) = true from rejection_3, show (rejectionChecks 32 rejected32_4) = true from rejection_4, show (rejectionChecks 32 rejected32_5) = true from rejection_5, show (rejectionChecks 32 rejected32_6) = true from rejection_6, show (rejectionChecks 32 rejected32_7) = true from rejection_7, Bool.and_true]
