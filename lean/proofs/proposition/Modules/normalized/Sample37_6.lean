import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 569048480 (.node 387987600 (.node 296281440 (.leaf 33256080) .empty) (.leaf 465585120)) (.node 661620960 (.leaf 598609440) (.leaf 698377680))) (.node 1068107040 (.node 982901920 (.node 931170240 (.leaf 864658080) .empty) (.leaf 1002798720)) (.node 1439081280 (.leaf 1163962800) (.leaf 1571349780))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2172730560 (.node 1989318240 (.node 1862340480 (.node 1775043270 (.leaf 1719083520) .empty) (.leaf 1978736760)) (.node 2017535520 (.leaf 1995364800) (.leaf 2041411680))) (.node 2366724360 (.node 2261413440 (.leaf 2211529320) (.leaf 2327925600)) (.node 2527462080 (.leaf 2401439040) (.leaf 2539555200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1588466880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3392120160 (.node 3181498320 (.node 2826766800 (.node 2793510720 (.leaf 2767644880) .empty) (.leaf 3126071520)) (.node 3341257920 (.leaf 3259095840) (.leaf 3362559200))) (.node 3724680960 (.node 3569485920 (.leaf 3491888400) (.leaf 3658168800)) (.node 3796309440 (.leaf 3776412640) (.leaf 3861617760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4788875520 (.node 4568553990 (.node 4364860500 (.node 4232592000 (.leaf 4161167010) .empty) (.leaf 4552387840)) (.node 4772247480 (.leaf 4655851200) (.leaf 4782828960))) (.node 5121436320 (.node 4966241280 (.leaf 4834922400) (.leaf 5054924160)) (.node 5194949760 (.leaf 5160235080) (.leaf 5276631360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3957473520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2757696480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6156069920 (.node 5742216480 (.node 5587021440 (.node 5561155600 (.leaf 5551207200) .empty) (.leaf 5620277520)) (.node 5975009040 (.leaf 5919582240) (.leaf 6134768640))) (.node 6475865760 (.node 6362996640 (.node 6285399120 (.leaf 6185630880) .empty) (.leaf 6451679520)) (.node 6569923360 (.leaf 6518191680) (.leaf 6589820160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7565758200 (.node 7158371220 (.node 6954677730 (.node 6934767840 (.leaf 6750984240) .empty) (.leaf 7026102720)) (.node 7449361920 (.leaf 7345898560) (.leaf 7552825280))) (.node 7759752000 (.node 7582386240 (.leaf 7576339680) (.leaf 7628433120)) (.node 7953745800 (.leaf 7914947040) (.leaf 8070142080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6655128480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8928279360 (.node 8413788240 (.node 8380532160 (.node 8354666320 (.leaf 8344717920) .empty) (.leaf 8407919520)) (.node 8667046080 (.leaf 8535727200) (.leaf 8713092960))) (.node 9137107980 (.node 8979141600 (.leaf 8949580640) (.leaf 9078909840)) (.node 9245190240 (.leaf 9156507360) (.leaf 9269376480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10139409280 (.node 9777287520 (.node 9728278560 (.node 9544494960 (.leaf 9383330880) .empty) (.leaf 9748188450)) (.node 9932482560 (.leaf 9819613440) (.leaf 9951881940))) (.node 10369850400 (.node 10346336000 (.leaf 10242872640) (.leaf 10359268920)) (.node 10421943840 (.leaf 10375896960) (.leaf 10553262720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9311702400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8126576640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5333065920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11329237920 (.node 11135244120 (.node 10863652800 (.node 10824854040 (.leaf 10747256520) .empty) (.leaf 11018847840)) (.node 11201430240 (.leaf 11174042880) (.leaf 11207298960))) (.node 11743091360 (.node 11506603680 (.node 11468096640 (.leaf 11460556800) .empty) (.leaf 11721790080)) (.node 11872420560 (.leaf 11772652320) (.leaf 11930618700))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12725993280 (.node 12338005680 (.node 12105213120 (.node 12062887200 (.leaf 12038700960) .empty) (.leaf 12176841600)) (.node 12570798240 (.leaf 12541699170) (.leaf 12613124160))) (.node 13139846720 (.node 12903359040 (.leaf 12745392660) (.leaf 12932920000)) (.node 13163361120 (.leaf 13152779640) (.leaf 13169407680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11950018080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13994940960 (.node 13657163520 (.node 13501968480 (.node 13474581120 (.leaf 13346773440) .empty) (.leaf 13540767240)) (.node 13928754840 (.leaf 13812358560) (.leaf 13967553600))) (.node 14300114400 (.node 14254067520 (.leaf 14122748640) (.leaf 14261607360)) (.node 14316742440 (.leaf 14306160960) (.leaf 14536602080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 30298847040 (.node 14898723840 (.node 14832211680 (.node 14743528800 (.leaf 14724129420) .empty) (.leaf 14856397920)) (.node 14970352320 (.leaf 14927822910) (.leaf 15131516400))) (.node 30689819160 (.node 30529081440 (.leaf 30516988320) (.leaf 30670419780)) (.node 30795130080 (.leaf 30728617920) (.leaf 30883812960))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14566163040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13215454560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 31478727280 (.node 31281500250 (.node 31077806760 (.node 31067225280 (.leaf 31061178720) .empty) (.leaf 31194203040)) (.node 31360483440 (.leaf 31337460000) (.leaf 31468076640))) (.node 31892580720 (.node 31617462240 (.leaf 31485193740) (.leaf 31659788160)) (.node 32053744800 (.leaf 31988436480) (.leaf 32073641600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 33023287440 (.node 32487495040 (.node 32358165840 (.node 32280568320 (.leaf 32191885440) .empty) (.leaf 32394922560)) (.node 32668555920 (.leaf 32590958400) (.leaf 32760262080))) (.node 33310499040 (.node 33092357760 (.leaf 33056543520) (.leaf 33263470240)) (.node 33463930500 (.leaf 33322592160) (.leaf 33483329880))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 32125373280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 34075010970 (.node 33854689440 (.node 33741227520 (.node 33677323680 (.leaf 33588640800) .empty) (.leaf 33832518720)) (.node 33871317480 (.leaf 33860736000) (.leaf 33987713760))) (.node 34261587360 (.node 34134740640 (.leaf 34130970720) (.leaf 34153994160)) (.node 34278704460 (.leaf 34272238000) (.leaf 34453298880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35384469120 (.node 35074079040 (.node 34918884000 (.node 34867152320 (.leaf 34847255520) .empty) (.leaf 34985396160)) (.node 35169583680 (.leaf 35151676560) (.leaf 35281005760))) (.node 35816798160 (.node 35553772800 (.leaf 35462066640) (.leaf 35617261680)) (.node 35885868480 (.leaf 35850054240) (.leaf 36056980960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34686091440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 33522128640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 31039008000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10708457760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36626029440 (.node 36382151520 (.node 36263907680 (.node 36257441220 (.leaf 36116102880) .empty) (.leaf 36315639360)) (.node 36470834400 (.leaf 36461134710) (.leaf 36534738240))) (.node 36868521690 (.node 36664828200 (.node 36654246720 (.leaf 36648200160) .empty) (.leaf 36781224480)) (.node 36928251360 (.leaf 36924481440) (.leaf 36947504880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37797046560 (.node 37512858240 (.node 37246809600 (.node 37072215180 (.leaf 37065748720) .empty) (.leaf 37479602160)) (.node 37712394720 (.leaf 37660663040) (.leaf 37778906880))) (.node 38177979840 (.node 37945187280 (.leaf 37867589760) (.leaf 37963094400)) (.node 38347283520 (.leaf 38255577360) (.leaf 38410772400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37055098080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39109150080 (.node 38897520480 (.node 38807889120 (.node 38679379200 (.leaf 38668069440) .empty) (.leaf 38850491680)) (.node 39050951940 (.leaf 38909613600) (.leaf 39057418400))) (.node 39328248960 (.node 39254645430 (.leaf 39175662240) (.leaf 39264345120)) (.node 39441710880 (.leaf 39419540160) (.leaf 39447757440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 40306368960 (.node 39846326520 (.node 39729930240 (.node 39717992160 (.leaf 39574735200) .empty) (.leaf 39741015600)) (.node 40040320320 (.leaf 39865725900) (.leaf 40273112880))) (.node 40661100480 (.node 40572417600 (.leaf 40454173760) (.leaf 40590557280)) (.node 40756605120 (.leaf 40738698000) (.leaf 40971490560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39458338920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38643564960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 41703124320 (.node 41472889920 (.node 41437075680 (.node 41204283120 (.leaf 41140794240) .empty) (.leaf 41461580160)) (.node 41644002400 (.leaf 41601399840) (.leaf 41691031200))) (.node 41969172960 (.node 41850929120 (.node 41844462660 (.leaf 41795218080) .empty) (.leaf 41902660800)) (.node 42057855840 (.leaf 42048156150) (.leaf 42121759680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 43099879680 (.node 42534526320 (.node 42511502880 (.node 42368245920 (.leaf 42251849640) .empty) (.leaf 42523440960)) (.node 42659236620 (.leaf 42639837240) (.leaf 42833831040))) (.node 43384068000 (.node 43247684480 (.leaf 43201398240) (.leaf 43365928320)) (.node 43532208720 (.leaf 43454611200) (.leaf 43550115840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 42213050880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 44484541920 (.node 43997793840 (.node 43874550720 (.node 43842598800 (.leaf 43765001280) .empty) (.leaf 43934304960)) (.node 44394910560 (.leaf 44230586400) (.leaf 44437513120))) (.node 44696171520 (.node 44588728800 (.leaf 44496635040) (.leaf 44637973380)) (.node 44851366560 (.leaf 44841666870) (.leaf 45045360360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 45893390400 (.node 45433347960 (.node 45316951680 (.node 45305013600 (.leaf 45278152920) .empty) (.leaf 45328037040)) (.node 45627341760 (.leaf 45472146720) (.leaf 45834268480))) (.node 46177578720 (.node 46041195200 (.leaf 45994908960) (.leaf 46159439040)) (.node 46325719440 (.leaf 46248121920) (.leaf 46343626560))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 45161756640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 43665233040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41049088080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 47231023840 (.node 46791304560 (.node 46668061440 (.node 46636109520 (.leaf 46558512000) .empty) (.leaf 46727815680)) (.node 47188421280 (.leaf 47024097120) (.leaf 47227790610))) (.node 47635177590 (.node 47382239520 (.node 47290145760 (.leaf 47278052640) .empty) (.leaf 47431484100)) (.node 47734727040 (.leaf 47644877280) (.leaf 47838871080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 48834705920 (.node 48265657440 (.node 48121547760 (.node 48110462400 (.leaf 48098524320) .empty) (.leaf 48226858680)) (.node 48627779200 (.leaf 48420852480) (.leaf 48686901120))) (.node 49041632640 (.node 48952949760 (.leaf 48941212320) (.leaf 48971089440)) (.node 49252254480 (.leaf 49137137280) (.leaf 49352022720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 47955267360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 50224994820 (.node 50021301330 (.node 49584815280 (.node 49521326400 (.leaf 49461572160) .empty) (.leaf 49817607840)) (.node 50083656480 (.leaf 50024534560) (.leaf 50175750240))) (.node 50632381800 (.node 50528237760 (.leaf 50438388000) (.leaf 50619448880)) (.node 50903973120 (.leaf 50748778080) (.leaf 51020369400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 52045765200 (.node 51734723040 (.node 51480411840 (.node 51421289920 (.leaf 51214363200) .empty) (.leaf 51628216640)) (.node 51764600160 (.leaf 51746460480) (.leaf 51930648000))) (.node 52255082880 (.node 52203731580 (.leaf 52145533440) (.leaf 52223130960)) (.node 52314837120 (.leaf 52268055840) (.leaf 52345069920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 51059168160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 49429620240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 53018505540 (.node 52843911120 (.node 52814812050 (.node 52611118560 (.leaf 52404191840) .empty) (.leaf 52818045280)) (.node 52969260960 (.leaf 52877167200) (.leaf 52999106160))) (.node 53457636960 (.node 53412959600 (.leaf 53231898720) (.leaf 53425892520)) (.node 53697483840 (.leaf 53542288800) (.leaf 53813880120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 54724158720 (.node 54421727360 (.node 54201867720 (.node 54007873920 (.leaf 53891477640) .empty) (.leaf 54273922560)) (.node 54528233760 (.leaf 54473459040) (.leaf 54558110880))) (.node 55016641680 (.node 54939044160 (.leaf 54839275920) (.leaf 54997242300)) (.node 55061566560 (.leaf 55046486880) (.leaf 55108347840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 53852678880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 55792616880 (.node 55611556000 (.node 55404629280 (.node 55197702560 (.leaf 55171836720) .empty) (.leaf 55608322770)) (.node 55670677920 (.leaf 55637421840) (.leaf 55762771680))) (.node 56219403240 (.node 55969982640 (.leaf 55812016260) (.leaf 56206470320)) (.node 56335799520 (.leaf 56251147680) (.leaf 56607390840))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 57790753020 (.node 57321744480 (.node 56995378440 (.node 56956579680 (.leaf 56801384640) .empty) (.leaf 57266969760)) (.node 57383366040 (.leaf 57351621600) (.leaf 57632786640))) (.node 57965347440 (.node 57839997600 (.leaf 57810152400) (.leaf 57932091360)) (.node 57994446510 (.leaf 57991213280) (.leaf 58198140000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 56646189600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 55138580640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 52378326000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 46458743760 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36104009760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 6 19088989920) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 3259095840, 3259095840, 9078909840, 9078909840, 28167899760, 28167899760, 31194203040, 31194203040, 47955267360, 47955267360, 50283192960, 50283192960, 53542288800, 61690028400, 61690028400, 69604975440, 69604975440, 84038114160, 84038114160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 6 15131516400 = 19088989920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 6 20 phases = true := by
  decide +kernel

theorem exactSample_37_6 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((19088989920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 6 (by decide) 19088989920 15131516400 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
