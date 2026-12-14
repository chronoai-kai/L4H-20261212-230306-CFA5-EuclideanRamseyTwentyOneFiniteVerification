import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 169303680 (.node 77597520 (.node 66512160 (.node 54774720 (.leaf 0) .empty) (.leaf 73513440)) (.node 129329200 (.leaf 116396280) (.leaf 155195040))) (.node 611080470 (.node 310390080 (.node 301260960 (.leaf 232792560) .empty) (.leaf 465585120)) (.node 719540640 (.leaf 665121600) (.leaf 823727520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1396755360 (.node 1138096960 (.node 1086365280 (.node 1034633600 (.leaf 989368380) .empty) (.leaf 1105764660)) (.node 1263731040 (.leaf 1217684160) (.leaf 1269777600))) (.node 1629547920 (.node 1596291840 (.leaf 1430011440) (.leaf 1611640800)) (.node 1764322560 (.leaf 1762572240) (.leaf 1862340480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 931170240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2172730560 (.node 2031644160 (.node 1991669680 (.node 1978736760 (.leaf 1939938000) .empty) (.leaf 2017535520)) (.node 2095133040 (.leaf 2056334280) (.leaf 2163601440))) (.node 2527462080 (.node 2410087680 (.leaf 2327925600) (.leaf 2473420950)) (.node 2686068000 (.leaf 2581881120) (.leaf 2793510720))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3473981280 (.node 3126071520 (.node 3000437440 (.node 2968105140 (.leaf 2948705760) .empty) (.leaf 3080024640)) (.node 3259095840 (.leaf 3132118080) (.leaf 3458632320))) (.node 3682355040 (.node 3624912720 (.leaf 3491888400) (.leaf 3626663040)) (.node 3791193120 (.leaf 3724680960) (.leaf 3802278480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2896974080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1928852640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4389802560 (.node 4035071040 (.node 3957473520 (.node 3918674760 (.leaf 3879876000) .empty) (.leaf 4025941920)) (.node 4272428160 (.leaf 4190266080) (.leaf 4335761430))) (.node 4722363360 (.node 4548408480 (.leaf 4444221600) (.leaf 4655851200)) (.node 4811046240 (.leaf 4759314560) (.leaf 4830445620))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5544695520 (.node 5317472160 (.node 5005040040 (.node 4994458560 (.leaf 4942365120) .empty) (.leaf 5121436320)) (.node 5354228880 (.leaf 5320972800) (.leaf 5487253200))) (.node 5703417720 (.node 5653533600 (.leaf 5587021440) (.leaf 5664618960)) (.node 5768082320 (.leaf 5742216480) (.leaf 5781015240))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4862777920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6584703840 (.node 6306562080 (.node 6198101910 (.node 6134768640 (.leaf 6016792320) .empty) (.leaf 6252143040)) (.node 6410748960 (.leaf 6381254880) (.leaf 6518191680))) (.node 6725118400 (.node 6673386720 (.leaf 6621655040) (.leaf 6692786100)) (.node 6856799040 (.leaf 6804705600) (.leaf 6983776800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7604556960 (.node 7407036000 (.node 7216569360 (.node 7187470290 (.leaf 7183313280) .empty) (.leaf 7349593680)) (.node 7515874080 (.leaf 7449361920) (.leaf 7565758200))) (.node 7848434880 (.node 7643355720 (.leaf 7630422800) (.leaf 7682154480)) (.node 7914947040 (.leaf 7879132800) (.leaf 7997109120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7179812640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5819814000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3841077240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8639190560 (.node 8447044320 (.node 8273089440 (.node 8243595360 (.leaf 8225337120) .empty) (.leaf 8380532160)) (.node 8555126580 (.leaf 8535727200) (.leaf 8587458880))) (.node 8870621760 (.node 8719139520 (.leaf 8667046080) (.leaf 8846117280)) (.node 9049810770 (.leaf 9045653760) (.leaf 9078909840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9544494960 (.node 9466897440 (.node 9378214560 (.node 9311702400 (.leaf 9269376480) .empty) (.leaf 9428098680)) (.node 9505696200 (.leaf 9492763280) (.leaf 9518629120))) (.node 9819613440 (.node 9741473280 (.leaf 9710775360) (.leaf 9777287520)) (.node 10105935840 (.leaf 10087677600) (.leaf 10135429920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9211934160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10732962240 (.node 10449799360 (.node 10398067680 (.node 10352422080 (.leaf 10309384800) .empty) (.leaf 10417467060)) (.node 10553262720 (.leaf 10501531040) (.leaf 10581480000))) (.node 11074274640 (.node 10912151250 (.leaf 10907994240) (.leaf 10941250320)) (.node 11174042880 (.leaf 11131716960) (.leaf 11209857120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11681953920 (.node 11406835440 (.node 11368036680 (.node 11329237920 (.leaf 11290439160) .empty) (.leaf 11380969600)) (.node 11603813760 (.leaf 11573115840) (.leaf 11639628000))) (.node 11997770400 (.node 11950018080 (.leaf 11756024280) (.leaf 11968276320)) (.node 12171725280 (.leaf 12105213120) (.leaf 12214762560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11240555040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10242872640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12725993280 (.node 12415603200 (.node 12363871520 (.node 12312139840 (.leaf 12279807540) .empty) (.leaf 12396203820)) (.node 12443820480 (.leaf 12423771360) (.leaf 12570798240))) (.node 13036383360 (.node 12774491730 (.leaf 12770334720) (.leaf 12994057440)) (.node 13102895520 (.leaf 13072197600) (.leaf 13152779640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13544294400 (.node 13346773440 (.node 13269175920 (.node 13243310080 (.leaf 13230377160) .empty) (.leaf 13307974680)) (.node 13466154240 (.leaf 13435456320) (.leaf 13501968480))) (.node 14034065760 (.node 13860110880 (.leaf 13812358560) (.leaf 13967553600)) (.node 14122748640 (.leaf 14077103040) (.leaf 14142148020))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13191578400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14588333760 (.node 14306160960 (.node 14277943680 (.node 14258544300 (.leaf 14226212000) .empty) (.leaf 14286111840)) (.node 14366626560 (.leaf 14323589280) (.leaf 14433138720))) (.node 14934538080 (.node 14856397920 (.leaf 14636832210) (.leaf 14898723840)) (.node 15053918880 (.leaf 14965236000) (.leaf 15092717640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30907689120 (.node 30695361840 (.node 30513732480 (.node 30495825360 (.leaf 30362801040) .empty) (.leaf 30529081440)) (.node 30855595680 (.leaf 30728617920) (.leaf 30861642240))) (.node 31136004900 (.node 31039008000 (.leaf 31019608620) (.leaf 31090739680)) (.node 31194203040 (.leaf 31142471360) (.leaf 31405832640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 15131516400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14174480320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12260408160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8168902560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 31996044080 (.node 31892580720 (.node 31814983200 (.node 31659788160 (.leaf 31514292810) .empty) (.leaf 31824112320)) (.node 31970178240 (.leaf 31956069600) (.leaf 31982116320))) (.node 32058861120 (.node 32047775760 (.node 32021909920 (.leaf 32008977000) .empty) (.leaf 32051859840)) (.node 32125373280 (.leaf 32070598560) (.leaf 32358165840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32881949100 (.node 32717936160 (.node 32557702320 (.node 32503661190 (.leaf 32391421920) .empty) (.leaf 32590958400)) (.node 32770029600 (.leaf 32723982720) (.leaf 32823750960))) (.node 33004811840 (.node 32953080160 (.leaf 32901348480) (.leaf 32998345380)) (.node 33268173120 (.leaf 33056543520) (.leaf 33322592160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 32376072960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 33910116240 (.node 33832518720 (.node 33742668960 (.node 33677323680 (.leaf 33655152960) .empty) (.leaf 33818410080)) (.node 33871317480 (.leaf 33844456800) (.leaf 33884250400))) (.node 34220506320 (.node 33987713760 (.leaf 33932939040) (.leaf 34179425280)) (.node 34253762400 (.leaf 34238413440) (.leaf 34366001670))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 34860685860 (.node 34686091440 (.node 34586323200 (.node 34453298880 (.leaf 34420042800) .empty) (.leaf 34632370080)) (.node 34763688960 (.leaf 34744289580) (.leaf 34815420640))) (.node 35184932640 (.node 34918884000 (.leaf 34867152320) (.leaf 35130513600)) (.node 35384469120 (.leaf 35229274080) (.leaf 35517493440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 34368647040 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33522128640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 35811255480 (.node 35733657960 (.node 35694859200 (.node 35680750560 (.leaf 35605009440) .empty) (.leaf 35706797280)) (.node 35772456720 (.leaf 35746590880) (.leaf 35795279520))) (.node 36100753920 (.node 36041765760 (.leaf 35850054240) (.leaf 36082846800)) (.node 36228342150 (.leaf 36116102880) (.leaf 36230987520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 36992854080 (.node 36677761120 (.node 36548431920 (.node 36448663680 (.leaf 36315639360) .empty) (.leaf 36626029440)) (.node 36729492800 (.leaf 36723026340) (.leaf 36781224480))) (.node 37295818560 (.node 37175181120 (.leaf 37091614560) (.leaf 37246809600)) (.node 37543091040 (.leaf 37379833920) (.leaf 37557199680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 36282383280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 38090682630 (.node 37904106240 (.node 37673595960 (.node 37634797200 (.leaf 37595998440) .empty) (.leaf 37712394720)) (.node 37963094400 (.leaf 37945187280) (.leaf 37978443360))) (.node 38177979840 (.node 38144723760 (.leaf 38093328000) (.leaf 38150592480)) (.node 38410772400 (.leaf 38311004160) (.leaf 38477284560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 39109150080 (.node 38759961240 (.node 38591833280 (.node 38585366820 (.leaf 38540101600) .empty) (.leaf 38643564960)) (.node 38953955040 (.leaf 38855194560) (.leaf 39037521600))) (.node 39419540160 (.node 39242174400 (.leaf 39158159040) (.leaf 39405431520)) (.node 39458338920 (.leaf 39431478240) (.leaf 39497137680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 38488369920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 37569137760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 35539664160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 40007064240 (.node 39825434880 (.node 39729930240 (.node 39574735200 (.leaf 39535936440) .empty) (.leaf 39766446720)) (.node 39953023110 (.leaf 39840783840) (.leaf 39955668480))) (.node 40273112880 (.node 40040320320 (.leaf 40012932960) (.leaf 40173344640)) (.node 40350710400 (.leaf 40339625040) (.leaf 40402442080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 41267772000 (.node 40899862080 (.node 40816295520 (.node 40505905440 (.leaf 40454173760) .empty) (.leaf 40848968160)) (.node 40971490560 (.leaf 40942391490) (.leaf 41104514880))) (.node 41385344000 (.node 41320679400 (.leaf 41293818720) (.leaf 41359478160)) (.node 41437075680 (.leaf 41398276920) (.leaf 41592270720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 40447707300 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 42264782560 (.node 42121759680 (.node 41902660800 (.node 41875273440 (.leaf 41818008960) .empty) (.leaf 42035685120)) (.node 42201965520 (.leaf 42135453360) (.leaf 42213050880))) (.node 42678636000 (.node 42316514240 (.leaf 42310047780) (.leaf 42368245920)) (.node 42762202560 (.leaf 42711308640) (.leaf 42804731970))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 43299416160 (.node 43221818640 (.node 43156159200 (.node 43130112480 (.leaf 42966855360) .empty) (.leaf 43183019880)) (.node 43260617400 (.leaf 43247684480) (.leaf 43273550320))) (.node 43765001280 (.node 43680349440 (.leaf 43454611200) (.leaf 43737613920)) (.node 43984100160 (.leaf 43898025600) (.leaf 43997793840))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 42833831040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 41703124320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 44696171520 (.node 44402117760 (.node 44178854720 (.node 44172388260 (.leaf 44127123040) .empty) (.leaf 44230586400)) (.node 44624543040 (.leaf 44540976480) (.leaf 44667072450))) (.node 45045360360 (.node 44992452960 (.leaf 44829195840) (.leaf 45018499680)) (.node 45122957880 (.leaf 45084159120) (.leaf 45135890800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 46034728740 (.node 45760366080 (.node 45542689920 (.node 45510945480 (.leaf 45316951680) .empty) (.leaf 45627341760)) (.node 45860134320 (.leaf 45846440640) (.leaf 45926646480))) (.node 46151125020 (.node 46092926880 (.leaf 46041195200) (.leaf 46144658560)) (.node 46325719440 (.leaf 46264458240) (.leaf 46425487680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 45161756640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 47101694640 (.node 46985298360 (.node 46907700840 (.node 46643163840 (.leaf 46529412930) .empty) (.leaf 46946499600)) (.node 47024097120 (.leaf 46998231280) (.leaf 47062895880))) (.node 47561310720 (.node 47405030400 (.leaf 47179292160) (.leaf 47489682240)) (.node 47708781120 (.leaf 47622706560) (.leaf 47722474800))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 48349224000 (.node 48013465500 (.node 47955267360 (.node 47903535680 (.leaf 47897069220) .empty) (.leaf 48006999040)) (.node 48188059920 (.leaf 48121547760) (.leaf 48287828160))) (.node 48731242560 (.node 48420852480 (.leaf 48391753410) (.leaf 48505504320)) (.node 48847638840 (.leaf 48808840080) (.leaf 48886437600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 47788986960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 46486883520 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 44064306000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 39523003520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31460251680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 4 14898723840) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 11406835440 =
      [0, 6983776800, 6983776800, 9544494960, 9544494960, 24443218800, 24443218800, 24908803920, 31892580720, 31892580720, 33056543520, 33056543520, 40971490560, 51679948320, 51679948320, 54706251600, 54706251600, 55171836720, 62853991200, 62853991200, 66578672160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 4 11406835440 = 14898723840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 4 20 phases = true := by
  decide +kernel

theorem exactSample_29_4 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 4 (by decide) 14898723840 11406835440 phases ?_ phasesBound witnessGap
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
