import TableIntervals

def accepted36 : List (ℕ × ℤ) :=
  [(3,17459442000),
  (4,18623404800),
  (5,18623404800),
  (6,16761064320),
  (58,18623404800),
  (122,18623404800),
  (174,16761064320),
  (175,18623404800),
  (176,18623404800),
  (177,17459442000)]

def rejected36_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,79149470400),
  (2,74493619200),
  (7,47914186320),
  (8,22348085760),
  (9,0),
  (10,34918884000),
  (11,32590958400),
  (12,2793510720),
  (13,20041323120),
  (14,18623404800),
  (15,0),
  (16,43003134720),
  (17,31765602960),
  (18,0),
  (19,30030240240),
  (20,4655851200),
  (21,698377680),
  (22,54939044160),
  (23,60526065600)]

def rejected36_1 : List (ℕ × ℤ) :=
  [(24,0),
  (25,9311702400),
  (26,4655851200),
  (27,22079478960),
  (28,37246809600),
  (29,4190266080),
  (30,0),
  (31,65181916800),
  (32,56886036480),
  (33,36506106000),
  (34,9311702400),
  (35,31215366000),
  (36,8380532160),
  (37,26538351840),
  (38,4423058640),
  (39,4190266080),
  (40,0),
  (41,60526065600),
  (42,30855595680),
  (43,1463267520)]

def rejected36_2 : List (ℕ × ℤ) :=
  [(44,46558512000),
  (45,0),
  (46,16761064320),
  (47,32590958400),
  (48,0),
  (49,19406434320),
  (50,8676813600),
  (51,1396755360),
  (52,21416915520),
  (53,27868595040),
  (54,4190266080),
  (55,11533813200),
  (56,32590958400),
  (57,4190266080),
  (59,46791304560),
  (60,13967553600),
  (61,9311702400),
  (62,31702114080),
  (63,5523532560),
  (64,25141596480)]

def rejected36_3 : List (ℕ × ℤ) :=
  [(65,2327925600),
  (66,57520925280),
  (67,23279256000),
  (68,60526065600),
  (69,4190266080),
  (70,25607181600),
  (71,4655851200),
  (72,0),
  (73,12338005680),
  (74,3724680960),
  (75,0),
  (76,57732554880),
  (77,6750984240),
  (78,13967553600),
  (79,4190266080),
  (80,0),
  (81,30030240240),
  (82,18581078880),
  (83,376049520),
  (84,2793510720)]

def rejected36_4 : List (ℕ × ℤ) :=
  [(85,16295479200),
  (86,38643564960),
  (87,11174042880),
  (88,51214363200),
  (89,46558512000),
  (90,0),
  (91,79149470400),
  (92,74493619200),
  (93,25141596480),
  (94,3259095840),
  (95,11639628000),
  (96,0),
  (97,2883046320),
  (98,23321581920),
  (99,11872420560),
  (100,4655851200),
  (101,931170240),
  (102,27935107200),
  (103,11406835440),
  (104,53076703680)]

def rejected36_5 : List (ℕ × ℤ) :=
  [(105,0),
  (106,3724680960),
  (107,29564655120),
  (108,8380532160),
  (109,4190266080),
  (110,16295479200),
  (111,18157819680),
  (112,65181916800),
  (113,18623404800),
  (114,43553371680),
  (115,2327925600),
  (116,16761064320),
  (117,18094330800),
  (118,10200546720),
  (119,4190266080),
  (120,0),
  (121,51447155760),
  (123,2793510720),
  (124,9311702400),
  (125,30368847600)]

def rejected36_6 : List (ℕ × ℤ) :=
  [(126,4190266080),
  (127,14034065760),
  (128,20485745280),
  (129,4190266080),
  (130,13332664800),
  (131,14750583120),
  (132,2793510720),
  (133,9311702400),
  (134,25141596480),
  (135,0),
  (136,79149470400),
  (137,4722363360),
  (138,11047065120),
  (139,65181916800),
  (140,4655851200),
  (141,37712394720),
  (142,29564655120),
  (143,11174042880),
  (144,0),
  (145,10687294800)]

def rejected36_7 : List (ℕ × ℤ) :=
  [(146,931170240),
  (147,5396554800),
  (148,61541887680),
  (149,60526065600),
  (150,0),
  (151,37712394720),
  (152,4655851200),
  (153,19823181840),
  (154,13036383360),
  (155,9311702400),
  (156,2793510720),
  (157,65181916800),
  (158,50283192960),
  (159,2095133040),
  (160,0),
  (161,11872420560),
  (162,0),
  (163,10137057840),
  (164,66282390720),
  (165,0)]

def rejected36_8 : List (ℕ × ℤ) :=
  [(166,23279256000),
  (167,15385471920),
  (168,0),
  (169,9311702400),
  (170,2327925600),
  (171,0),
  (172,931170240),
  (173,71193442320),
  (178,51214363200),
  (179,46558512000)]

def rejected36 : List (ℕ × ℤ) := rejected36_0 ++ rejected36_1 ++ rejected36_2 ++ rejected36_3 ++ rejected36_4 ++ rejected36_5 ++ rejected36_6 ++ rejected36_7 ++ rejected36_8

theorem checked_keys_36 : (accepted36.map Prod.fst).toFinset ∪
    (rejected36.map Prod.fst).toFinset = Finset.range (5*36) := by
  decide +kernel

theorem period_card_36 : (tablePeriodIntervals 36 accepted36).card = 10 := by
  decide +kernel

theorem admissible_36 : ∀ entry ∈ accepted36, tableEntryAdmissible 36 entry := by
  intro entry member
  simp only [accepted36, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 36 rejected36_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 36 rejected36_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 36 rejected36_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 36 rejected36_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 36 rejected36_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 36 rejected36_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 36 rejected36_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 36 rejected36_7 = true := by
  decide +kernel

private theorem rejection_8 : rejectionChecks 36 rejected36_8 = true := by
  decide +kernel

theorem checked_rejections_36 : ∀ entry ∈ rejected36,
    (((36-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((36 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 36 (by decide)
  simp only [rejected36, rejectionChecks_append,
    show (rejectionChecks 36 rejected36_0) = true from rejection_0, show (rejectionChecks 36 rejected36_1) = true from rejection_1, show (rejectionChecks 36 rejected36_2) = true from rejection_2, show (rejectionChecks 36 rejected36_3) = true from rejection_3, show (rejectionChecks 36 rejected36_4) = true from rejection_4, show (rejectionChecks 36 rejected36_5) = true from rejection_5, show (rejectionChecks 36 rejected36_6) = true from rejection_6, show (rejectionChecks 36 rejected36_7) = true from rejection_7, show (rejectionChecks 36 rejected36_8) = true from rejection_8, Bool.and_true]
