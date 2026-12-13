import TableIntervals

def accepted31 : List (ℕ × ℤ) :=
  [(4,15247912680),
  (5,16295479200),
  (50,15829894080),
  (105,15829894080),
  (150,16295479200),
  (151,15247912680)]

def rejected31_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,67509842400),
  (2,62853991200),
  (3,17897639760),
  (6,41382300960),
  (7,28167899760),
  (8,31194203040),
  (9,30263032800),
  (10,57034177200),
  (11,57034177200),
  (12,16295479200),
  (13,29719850160),
  (14,36357965280),
  (15,2327925600),
  (16,5121436320),
  (17,4888643760),
  (18,931170240),
  (19,47024097120),
  (20,51214363200),
  (21,32143280400)]

def rejected31_1 : List (ℕ × ℤ) :=
  [(22,5819814000),
  (23,20002253040),
  (24,32590958400),
  (25,3491888400),
  (26,59362102800),
  (27,4677014160),
  (28,46812467520),
  (29,232792560),
  (30,27300218400),
  (31,7216569360),
  (32,22270488240),
  (33,2632346640),
  (34,1862340480),
  (35,5674318650),
  (36,413853440),
  (37,1363499280),
  (38,39574735200),
  (39,16993856880),
  (40,11174042880),
  (41,1163962800)]

def rejected31_2 : List (ℕ × ℤ) :=
  [(42,17480604960),
  (43,7639828560),
  (44,931170240),
  (45,17459442000),
  (46,13036383360),
  (47,2095133040),
  (48,29099070000),
  (49,3724680960),
  (51,39341942640),
  (52,10475665200),
  (53,5819814000),
  (54,24676011360),
  (55,22115293200),
  (56,1862340480),
  (57,21945989520),
  (58,18623404800),
  (59,50050400400),
  (60,23279256000),
  (61,4655851200),
  (62,0)]

def rejected31_3 : List (ℕ × ℤ) :=
  [(63,10010080080),
  (64,2172730560),
  (65,22115293200),
  (66,7449361920),
  (67,12803590800),
  (68,3724680960),
  (69,7449361920),
  (70,24972292800),
  (71,2632346640),
  (72,3724680960),
  (73,18856197360),
  (74,33522128640),
  (75,11639628000),
  (76,43066623600),
  (77,38410772400),
  (78,69837768000),
  (79,65181916800),
  (80,24443218800),
  (81,2560718160),
  (82,13036383360)]

def rejected31_4 : List (ℕ × ℤ) :=
  [(83,27236729520),
  (84,17298277920),
  (85,11110554000),
  (86,4423058640),
  (87,698377680),
  (88,23279256000),
  (89,8613324720),
  (90,13967553600),
  (91,27081534480),
  (92,26072766720),
  (93,7216569360),
  (94,3026303280),
  (95,12803590800),
  (96,58198140000),
  (97,17459442000),
  (98,11470324320),
  (99,2095133040),
  (100,13967553600),
  (101,11406835440),
  (102,5587021440)]

def rejected31_5 : List (ℕ × ℤ) :=
  [(103,1396755360),
  (104,45161756640),
  (106,2095133040),
  (107,6983776800),
  (108,5587021440),
  (109,1629547920),
  (110,18623404800),
  (111,3957473520),
  (112,11131716960),
  (113,11660790960),
  (114,931170240),
  (115,24908803920),
  (116,19088989920),
  (117,68673805200),
  (118,3924217440),
  (119,10889518640),
  (120,6838281450),
  (121,9544494960),
  (122,7377733440),
  (123,10398067680)]

def rejected31_6 : List (ℕ × ℤ) :=
  [(124,0),
  (125,8782628400),
  (126,4190266080),
  (127,54960207120),
  (128,3513051360),
  (129,48886437600),
  (130,32590958400),
  (131,3491888400),
  (132,3008396160),
  (133,9777287520),
  (134,3939566400),
  (135,57034177200),
  (136,43532208720),
  (137,4888643760),
  (138,6983776800),
  (139,23512048560),
  (140,12803590800),
  (141,58473258480),
  (142,310390080),
  (143,19787367600)]

def rejected31_7 : List (ℕ × ℤ) :=
  [(144,51214363200),
  (145,41902660800),
  (146,5819814000),
  (147,1163962800),
  (148,1396755360),
  (149,61169668560),
  (152,9749900160),
  (153,45394549200),
  (154,40738698000)]

def rejected31 : List (ℕ × ℤ) := rejected31_0 ++ rejected31_1 ++ rejected31_2 ++ rejected31_3 ++ rejected31_4 ++ rejected31_5 ++ rejected31_6 ++ rejected31_7

theorem checked_keys_31 : (accepted31.map Prod.fst).toFinset ∪
    (rejected31.map Prod.fst).toFinset = Finset.range (5*31) := by
  decide +kernel

theorem period_card_31 : (tablePeriodIntervals 31 accepted31).card = 6 := by
  decide +kernel

theorem admissible_31 : ∀ entry ∈ accepted31, tableEntryAdmissible 31 entry := by
  intro entry member
  simp only [accepted31, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 31 rejected31_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 31 rejected31_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 31 rejected31_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 31 rejected31_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 31 rejected31_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 31 rejected31_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 31 rejected31_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 31 rejected31_7 = true := by
  decide +kernel

theorem checked_rejections_31 : ∀ entry ∈ rejected31,
    (((31-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((31 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 31 (by decide)
  simp only [rejected31, rejectionChecks_append,
    show (rejectionChecks 31 rejected31_0) = true from rejection_0, show (rejectionChecks 31 rejected31_1) = true from rejection_1, show (rejectionChecks 31 rejected31_2) = true from rejection_2, show (rejectionChecks 31 rejected31_3) = true from rejection_3, show (rejectionChecks 31 rejected31_4) = true from rejection_4, show (rejectionChecks 31 rejected31_5) = true from rejection_5, show (rejectionChecks 31 rejected31_6) = true from rejection_6, show (rejectionChecks 31 rejected31_7) = true from rejection_7, Bool.and_true]
