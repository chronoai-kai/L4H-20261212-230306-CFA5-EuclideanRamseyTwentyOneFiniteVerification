import TableIntervals

def accepted29 : List (ℕ × ℤ) :=
  [(3,16295479200),
  (4,14898723840),
  (5,13191578400),
  (11,16295479200),
  (35,16295479200),
  (43,15364308960),
  (70,15597101520),
  (75,15597101520),
  (102,15364308960),
  (110,16295479200),
  (134,16295479200),
  (140,13191578400),
  (141,14898723840),
  (142,16295479200)]

def rejected29_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,62853991200),
  (2,58198140000),
  (6,3026303280),
  (7,1163962800),
  (8,28400692320),
  (9,25607181600),
  (10,54706251600),
  (12,6052606560),
  (13,34305158160),
  (14,2327925600),
  (15,4655851200),
  (16,4190266080),
  (17,12648395760),
  (18,42833831040),
  (19,46558512000),
  (20,28830463200),
  (21,3491888400),
  (22,1360941120),
  (23,27935107200)]

def rejected29_1 : List (ℕ × ℤ) :=
  [(24,698377680),
  (25,12624519600),
  (26,44738497440),
  (27,9311702400),
  (28,25734159360),
  (29,6750984240),
  (30,20563342800),
  (31,3698815120),
  (32,931170240),
  (33,48886437600),
  (34,8380532160),
  (36,18157819680),
  (37,13734761040),
  (38,25607181600),
  (39,17541604080),
  (40,43384068000),
  (41,11639628000),
  (42,16761064320),
  (44,1862340480),
  (45,26771144400)]

def rejected29_2 : List (ℕ × ℤ) :=
  [(46,55870214400),
  (47,40273112880),
  (48,35384469120),
  (49,8147739600),
  (50,25395552000),
  (51,23131115280),
  (52,3724680960),
  (53,47383867440),
  (54,18623404800),
  (55,47722474800),
  (56,22348085760),
  (57,4655851200),
  (58,0),
  (59,9078909840),
  (60,1551950400),
  (61,47955267360),
  (62,5587021440),
  (63,10475665200),
  (64,1862340480),
  (65,4655851200)]

def rejected29_3 : List (ℕ × ℤ) :=
  [(66,15110353440),
  (67,4888643760),
  (68,18856197360),
  (69,9544494960),
  (71,40738698000),
  (72,36082846800),
  (73,65181916800),
  (74,60526065600),
  (76,10708457760),
  (77,10708457760),
  (78,23744841120),
  (79,18644567760),
  (80,5819814000),
  (81,2095133040),
  (82,23279256000),
  (83,9078909840),
  (84,42135453360),
  (85,25995169200),
  (86,24676011360),
  (87,6750984240)]

def rejected29_4 : List (ℕ × ℤ) :=
  [(88,2560718160),
  (89,11406835440),
  (90,53542288800),
  (91,15131516400),
  (92,34580276640),
  (93,5819814000),
  (94,10623805920),
  (95,8359369200),
  (96,2793510720),
  (97,43532208720),
  (98,39109150080),
  (99,45394549200),
  (100,6983776800),
  (101,5354228880),
  (103,16993856880),
  (104,3026303280),
  (105,44548030800),
  (106,9393864480),
  (107,8147739600),
  (108,20020160160)]

def rejected29_5 : List (ℕ × ℤ) :=
  [(109,15597101520),
  (111,5354228880),
  (112,52378326000),
  (113,10010080080),
  (114,30056106080),
  (115,10087677600),
  (116,0),
  (117,8020761840),
  (118,11872420560),
  (119,50558311440),
  (120,9132631200),
  (121,33056543520),
  (122,5819814000),
  (123,11908234800),
  (124,10708457760),
  (125,4924458000),
  (126,54706251600),
  (127,41669868240),
  (128,2172730560),
  (129,6983776800)]

def rejected29_6 : List (ℕ × ℤ) :=
  [(130,22115293200),
  (131,11872420560),
  (132,54092525760),
  (133,16528271760),
  (135,46558512000),
  (136,8147739600),
  (137,1629547920),
  (138,16295479200),
  (139,25141596480),
  (143,43066623600),
  (144,38410772400)]

def rejected29 : List (ℕ × ℤ) := rejected29_0 ++ rejected29_1 ++ rejected29_2 ++ rejected29_3 ++ rejected29_4 ++ rejected29_5 ++ rejected29_6

theorem checked_keys_29 : (accepted29.map Prod.fst).toFinset ∪
    (rejected29.map Prod.fst).toFinset = Finset.range (5*29) := by
  decide +kernel

theorem period_card_29 : (tablePeriodIntervals 29 accepted29).card = 14 := by
  decide +kernel

theorem admissible_29 : ∀ entry ∈ accepted29, tableEntryAdmissible 29 entry := by
  intro entry member
  simp only [accepted29, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 29 rejected29_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 29 rejected29_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 29 rejected29_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 29 rejected29_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 29 rejected29_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 29 rejected29_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 29 rejected29_6 = true := by
  decide +kernel

theorem checked_rejections_29 : ∀ entry ∈ rejected29,
    (((29-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((29 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 29 (by decide)
  simp only [rejected29, rejectionChecks_append,
    show (rejectionChecks 29 rejected29_0) = true from rejection_0, show (rejectionChecks 29 rejected29_1) = true from rejection_1, show (rejectionChecks 29 rejected29_2) = true from rejection_2, show (rejectionChecks 29 rejected29_3) = true from rejection_3, show (rejectionChecks 29 rejected29_4) = true from rejection_4, show (rejectionChecks 29 rejected29_5) = true from rejection_5, show (rejectionChecks 29 rejected29_6) = true from rejection_6, Bool.and_true]
