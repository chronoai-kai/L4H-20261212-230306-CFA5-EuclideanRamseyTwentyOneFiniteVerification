import TableIntervals

def accepted28 : List (ℕ × ℤ) :=
  [(4,13967553600),
  (136,13967553600)]

def rejected28_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,60526065600),
  (2,55870214400),
  (3,18623404800),
  (5,38281443200),
  (6,18157819680),
  (7,0),
  (8,16761064320),
  (9,51679948320),
  (10,0),
  (11,13967553600),
  (12,25762376640),
  (13,25586018640),
  (14,0),
  (15,5819814000),
  (16,1862340480),
  (17,43299416160),
  (18,46558512000),
  (19,28919998800),
  (20,4655851200)]

def rejected28_1 : List (ℕ × ℤ) :=
  [(21,17172928080),
  (22,27935107200),
  (23,1396755360),
  (24,51214363200),
  (25,43701512400),
  (26,9311702400),
  (27,24951129840),
  (28,6518191680),
  (29,19709770080),
  (30,3362559200),
  (31,465585120),
  (32,1862340480),
  (33,3491888400),
  (34,37246809600),
  (35,0),
  (36,10242872640),
  (37,1163962800),
  (38,15533612640),
  (39,6412376880),
  (40,0)]

def rejected28_2 : List (ℕ × ℤ) :=
  [(41,22736073360),
  (42,3259095840),
  (43,27935107200),
  (44,931170240),
  (45,39109150080),
  (46,35850054240),
  (47,9311702400),
  (48,25226248320),
  (49,4296080880),
  (50,0),
  (51,46833630480),
  (52,2560718160),
  (53,46558512000),
  (54,21882500640),
  (55,4655851200),
  (56,0),
  (57,8613324720),
  (58,1241560320),
  (59,45627341760),
  (60,4655851200)]

def rejected28_3 : List (ℕ × ℤ) :=
  [(61,9311702400),
  (62,931170240),
  (63,23356853520),
  (64,13882901760),
  (65,3491888400),
  (66,16761064320),
  (67,1701176400),
  (68,9311702400),
  (69,37246809600),
  (70,0),
  (71,60526065600),
  (72,23279256000),
  (73,6357027600),
  (74,12105213120),
  (75,24443218800),
  (76,18708056640),
  (77,9234104880),
  (78,2793510720),
  (79,23279256000),
  (80,0)]

def rejected28_4 : List (ℕ × ℤ) :=
  [(81,40971490560),
  (82,25451986560),
  (83,23977633680),
  (84,6518191680),
  (85,2327925600),
  (86,10708457760),
  (87,51214363200),
  (88,30030240240),
  (89,32866076880),
  (90,0),
  (91,14073368400),
  (92,7364710080),
  (93,1396755360),
  (94,40505905440),
  (95,34453298880),
  (96,7449361920),
  (97,4655851200),
  (98,3259095840),
  (99,9854885040),
  (100,4655851200)]

def rejected28_5 : List (ℕ × ℤ) :=
  [(101,11068228080),
  (102,10877761440),
  (103,698377680),
  (104,3724680960),
  (105,0),
  (106,60526065600),
  (107,2095133040),
  (108,931170240),
  (109,10242872640),
  (110,29228399200),
  (111,9932482560),
  (112,0),
  (113,7639828560),
  (114,11174042880),
  (115,48357363600),
  (116,46558512000),
  (117,31194203040),
  (118,4655851200),
  (119,15418030320),
  (120,0)]

def rejected28_6 : List (ℕ × ℤ) :=
  [(121,3670959600),
  (122,51214363200),
  (123,38643564960),
  (124,30728617920),
  (125,4655851200),
  (126,0),
  (127,7004939760),
  (128,1241560320),
  (129,18623404800),
  (130,0),
  (131,37712394720),
  (132,931170240),
  (133,0),
  (134,8846117280),
  (135,52248996800),
  (137,13967553600),
  (138,41902660800),
  (139,37246809600)]

def rejected28 : List (ℕ × ℤ) := rejected28_0 ++ rejected28_1 ++ rejected28_2 ++ rejected28_3 ++ rejected28_4 ++ rejected28_5 ++ rejected28_6

theorem checked_keys_28 : (accepted28.map Prod.fst).toFinset ∪
    (rejected28.map Prod.fst).toFinset = Finset.range (5*28) := by
  decide +kernel

theorem period_card_28 : (tablePeriodIntervals 28 accepted28).card = 2 := by
  decide +kernel

theorem admissible_28 : ∀ entry ∈ accepted28, tableEntryAdmissible 28 entry := by
  intro entry member
  simp only [accepted28, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 28 rejected28_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 28 rejected28_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 28 rejected28_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 28 rejected28_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 28 rejected28_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 28 rejected28_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 28 rejected28_6 = true := by
  decide +kernel

theorem checked_rejections_28 : ∀ entry ∈ rejected28,
    (((28-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((28 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 28 (by decide)
  simp only [rejected28, rejectionChecks_append,
    show (rejectionChecks 28 rejected28_0) = true from rejection_0, show (rejectionChecks 28 rejected28_1) = true from rejection_1, show (rejectionChecks 28 rejected28_2) = true from rejection_2, show (rejectionChecks 28 rejected28_3) = true from rejection_3, show (rejectionChecks 28 rejected28_4) = true from rejection_4, show (rejectionChecks 28 rejected28_5) = true from rejection_5, show (rejectionChecks 28 rejected28_6) = true from rejection_6, Bool.and_true]
