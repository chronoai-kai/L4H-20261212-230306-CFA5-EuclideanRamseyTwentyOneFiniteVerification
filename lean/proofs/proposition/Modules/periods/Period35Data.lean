import TableIntervals

def accepted35 : List (ℕ × ℤ) :=
  [(3,16295479200),
  (4,18623404800),
  (5,17459442000),
  (6,15985089120),
  (40,18623404800),
  (135,18623404800),
  (169,15985089120),
  (170,17459442000),
  (171,18623404800),
  (172,16295479200)]

def rejected35_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,76821544800),
  (2,72165693600),
  (7,8147739600),
  (8,31194203040),
  (9,35384469120),
  (10,20951330400),
  (11,4888643760),
  (12,66345879600),
  (13,17925027120),
  (14,16295479200),
  (15,32202970800),
  (16,32971891680),
  (17,2327925600),
  (18,6052606560),
  (19,6285399120),
  (20,2327925600),
  (21,55404629280),
  (22,60526065600),
  (23,55870214400)]

def rejected35_1 : List (ℕ × ℤ) :=
  [(24,35277026400),
  (25,5819814000),
  (26,22455528480),
  (27,37246809600),
  (28,4888643760),
  (29,698377680),
  (30,64017954000),
  (31,55849051440),
  (32,35977032000),
  (33,3957473520),
  (34,30432336480),
  (35,8147739600),
  (36,25684779120),
  (37,4015671660),
  (38,3724680960),
  (39,8613324720),
  (41,10242872640),
  (42,3957473520),
  (43,24210426240),
  (44,19321782480)]

def rejected35_2 : List (ℕ × ℤ) :=
  [(45,12803590800),
  (46,30263032800),
  (47,21533311800),
  (48,53965548000),
  (49,16295479200),
  (50,0),
  (51,18856197360),
  (52,14433138720),
  (53,2560718160),
  (54,33754921200),
  (55,1163962800),
  (56,24443218800),
  (57,47256889680),
  (58,42368245920),
  (59,10475665200),
  (60,31532810400),
  (61,6708658320),
  (62,25374389040),
  (63,3259095840),
  (64,56970688320)]

def rejected35_3 : List (ℕ × ℤ) :=
  [(65,3200897700),
  (66,59362102800),
  (67,54706251600),
  (68,25141596480),
  (69,4655851200),
  (70,0),
  (71,11872420560),
  (72,3414290880),
  (73,26771144400),
  (74,55404629280),
  (75,5819814000),
  (76,12803590800),
  (77,3259095840),
  (78,7914947040),
  (79,28323094800),
  (80,17353627200),
  (81,5354228880),
  (82,23046463440),
  (83,16761064320),
  (84,14665931280)]

def rejected35_4 : List (ℕ × ℤ) :=
  [(85,11639628000),
  (86,47722474800),
  (87,43066623600),
  (88,79149470400),
  (89,74493619200),
  (90,29099070000),
  (91,22813670880),
  (92,15597101520),
  (93,12570798240),
  (94,29331862560),
  (95,23385070800),
  (96,12415603200),
  (97,5354228880),
  (98,1629547920),
  (99,27935107200),
  (100,0),
  (101,51912740880),
  (102,13967553600),
  (103,3802278480),
  (104,28866277440)]

def rejected35_5 : List (ℕ × ℤ) :=
  [(105,8147739600),
  (106,3957473520),
  (107,15597101520),
  (108,67509842400),
  (109,62853991200),
  (110,37537800300),
  (111,41839171920),
  (112,8147739600),
  (113,15364308960),
  (114,16718738400),
  (115,9205887600),
  (116,2793510720),
  (117,52843911120),
  (118,48420852480),
  (119,16295479200),
  (120,9311702400),
  (121,6983776800),
  (122,6052606560),
  (123,2095133040),
  (124,21882500640)]

def rejected35_6 : List (ℕ × ℤ) :=
  [(125,5819814000),
  (126,1629547920),
  (127,52801585200),
  (128,11057646600),
  (129,10475665200),
  (130,4655851200),
  (131,21416915520),
  (132,16528271760),
  (133,5587021440),
  (134,6285399120),
  (136,5121436320),
  (137,37014017040),
  (138,28924475580),
  (139,11018847840),
  (140,0),
  (141,10306361520),
  (142,698377680),
  (143,4761666000),
  (144,59340939840),
  (145,58198140000)]

def rejected35_7 : List (ℕ × ℤ) :=
  [(146,40040320320),
  (147,6518191680),
  (148,3491888400),
  (149,3599331120),
  (150,0),
  (151,5461671600),
  (152,66345879600),
  (153,61690028400),
  (154,47256889680),
  (155,38410772400),
  (156,6983776800),
  (157,26305559280),
  (158,14665931280),
  (159,7766806320),
  (160,1551950400),
  (161,24443218800),
  (162,16761064320),
  (163,55870214400),
  (164,30728617920),
  (165,1163962800)]

def rejected35_8 : List (ℕ × ℤ) :=
  [(166,1163962800),
  (167,2095133040),
  (168,32590958400),
  (173,50050400400),
  (174,45394549200)]

def rejected35 : List (ℕ × ℤ) := rejected35_0 ++ rejected35_1 ++ rejected35_2 ++ rejected35_3 ++ rejected35_4 ++ rejected35_5 ++ rejected35_6 ++ rejected35_7 ++ rejected35_8

theorem checked_keys_35 : (accepted35.map Prod.fst).toFinset ∪
    (rejected35.map Prod.fst).toFinset = Finset.range (5*35) := by
  decide +kernel

theorem period_card_35 : (tablePeriodIntervals 35 accepted35).card = 10 := by
  decide +kernel

theorem admissible_35 : ∀ entry ∈ accepted35, tableEntryAdmissible 35 entry := by
  intro entry member
  simp only [accepted35, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 35 rejected35_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 35 rejected35_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 35 rejected35_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 35 rejected35_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 35 rejected35_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 35 rejected35_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 35 rejected35_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 35 rejected35_7 = true := by
  decide +kernel

private theorem rejection_8 : rejectionChecks 35 rejected35_8 = true := by
  decide +kernel

theorem checked_rejections_35 : ∀ entry ∈ rejected35,
    (((35-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((35 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 35 (by decide)
  simp only [rejected35, rejectionChecks_append,
    show (rejectionChecks 35 rejected35_0) = true from rejection_0, show (rejectionChecks 35 rejected35_1) = true from rejection_1, show (rejectionChecks 35 rejected35_2) = true from rejection_2, show (rejectionChecks 35 rejected35_3) = true from rejection_3, show (rejectionChecks 35 rejected35_4) = true from rejection_4, show (rejectionChecks 35 rejected35_5) = true from rejection_5, show (rejectionChecks 35 rejected35_6) = true from rejection_6, show (rejectionChecks 35 rejected35_7) = true from rejection_7, show (rejectionChecks 35 rejected35_8) = true from rejection_8, Bool.and_true]
