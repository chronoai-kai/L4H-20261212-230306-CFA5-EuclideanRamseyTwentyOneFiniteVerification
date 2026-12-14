import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 853572720 (.node 465585120 (.node 129329200 (.node 66512160 (.leaf 42325920) .empty) (.leaf 299304720)) (.node 592562880 (.leaf 523783260) (.leaf 814773960))) (.node 1513151640 (.node 1217684160 (.node 1130706720 (.leaf 1086365280) .empty) (.leaf 1363499280)) (.node 1810608800 (.leaf 1611640800) (.leaf 1813331520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 2534852320 (.node 2194901280 (.node 2172730560 (.leaf 2158621920) .empty) (.leaf 2502520020)) (.node 2832309480 (.leaf 2708858880) (.leaf 2865139200))) (.node 3396032640 (.node 3341257920 (.leaf 3313870560) (.leaf 3368645280)) (.node 3753780030 (.leaf 3491888400) (.leaf 3791193120))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5005040040 (.node 4743148410 (.node 4512594240 (.node 4323290400 (.leaf 4190266080) .empty) (.leaf 4655851200)) (.node 4888643760 (.leaf 4855387680) (.leaf 4940375440))) (.node 5587021440 (.node 5375391840 (.leaf 5276631360) (.leaf 5387484960)) (.node 5664618960 (.leaf 5660534880) (.leaf 5897411520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6673386720 (.node 6285399120 (.node 6052606560 (.node 5994408420 (.leaf 5925628800) .empty) (.leaf 6160049280)) (.node 6451679520 (.leaf 6324197880) (.leaf 6621655040))) (.node 14475464640 (.node 14003367840 (.leaf 6983776800) (.leaf 14433138720)) (.node 14732443440 (.leaf 14695030350) (.leaf 14795260480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5919582240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3879876000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 16243747520 (.node 15796638000 (.node 15519504000 (.node 15286711440 (.leaf 14898723840) .empty) (.leaf 15650822880)) (.node 15881625760 (.leaf 15829894080) (.leaf 15946290360))) (.node 16860832560 (.node 16591760640 (.node 16528271760 (.leaf 16295479200) .empty) (.leaf 16605869280)) (.node 16935658740 (.leaf 16916259360) (.leaf 16967991040))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 17925027120 (.node 17829171360 (.node 17298277920 (.node 17265448200 (.leaf 17226649440) .empty) (.leaf 17692234560)) (.node 17883946080 (.leaf 17856558720) (.leaf 17911333440))) (.node 18647909280 (.node 18584606040 (.leaf 18313014720) (.leaf 18623404800)) (.node 18756429120 (.leaf 18649270640) (.leaf 18914395500))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 17141997600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 19903763880 (.node 19321782480 (.node 19244184960 (.node 19176287130 (.leaf 18989221680) .empty) (.leaf 19258293600)) (.node 19808530560 (.leaf 19606306720) (.leaf 19820623680))) (.node 20199231360 (.node 20097757680 (.leaf 20020160160) (.leaf 20165655510)) (.node 20427547140 (.leaf 20330550240) (.leaf 20593188000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 21846686400 (.node 21294393120 (.node 20951330400 (.node 20884818240 (.leaf 20718537840) .empty) (.leaf 21054793760)) (.node 21727305600 (.leaf 21416915520) (.leaf 21779037280))) (.node 22115293200 (.node 21949012800 (.leaf 21924826560) (.leaf 22076494440)) (.node 22348085760 (.leaf 22240643040) (.leaf 22406283900))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 20692672000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 18945732960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 14800705920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 23494141440 (.node 23013207360 (.node 22736073360 (.node 22503280800 (.leaf 22481110080) .empty) (.leaf 22813670880)) (.node 23124060960 (.leaf 23025300480) (.leaf 23395652280))) (.node 24385020660 (.node 24055231200 (.node 23744841120 (.leaf 23545304640) .empty) (.leaf 24077401920)) (.node 24591359520 (.leaf 24417352960) (.leaf 24609499200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 25636280670 (.node 25168983840 (.node 25114209120 (.node 25086821760 (.leaf 24908803920) .empty) (.leaf 25141596480)) (.node 25490785320 (.leaf 25374389040) (.leaf 25503718240))) (.node 25898172300 (.node 25691833440 (.leaf 25673693760) (.leaf 25865840000)) (.node 26227961760 (.leaf 26205791040) (.leaf 26538351840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 24646912290 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 27802082880 (.node 27314327040 (.node 26887540680 (.node 26789051520 (.leaf 26737888320) .empty) (.leaf 27269985600)) (.node 27779912160 (.leaf 27547119600) (.leaf 27788080320))) (.node 28167899760 (.node 27876909060 (.leaf 27808129440) (.leaf 27935107200)) (.node 28334180160 (.leaf 28206698520) (.leaf 28358366400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 29690004960 (.node 29331862560 (.node 28866277440 (.node 28555887360 (.leaf 28504155680) .empty) (.leaf 29228399200)) (.node 29564655120 (.leaf 29398374720) (.leaf 29590520960))) (.node 30229776720 (.node 30083961600 (.leaf 29952642720) (.leaf 30117537450)) (.node 30379429080 (.leaf 30263032800) (.leaf 30462569280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 28436506560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 26590083520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 31368797460 (.node 31039008000 (.node 30961410480 (.node 30728617920 (.leaf 30676886240) .empty) (.leaf 31024899360)) (.node 31337460000 (.leaf 31293971280) (.leaf 31349398080))) (.node 31698586920 (.node 31635283680 (.leaf 31526763840) (.leaf 31659788160)) (.node 31970178240 (.leaf 31731416640) (.leaf 32125373280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 33141195360 (.node 32590958400 (.node 32399246880 (.node 32371859520 (.leaf 32358165840) .empty) (.leaf 32426634240)) (.node 33017744760 (.leaf 32984915040) (.leaf 33056543520))) (.node 33422360400 (.node 33347534220 (.leaf 33315201920) (.leaf 33366933600)) (.node 33691432320 (.leaf 33677323680) (.leaf 33754921200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 32344472160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 34632370080 (.node 34401567200 (.node 34281767520 (.node 34241669280 (.leaf 34039445440) .empty) (.leaf 34336902600)) (.node 34486554960 (.leaf 34453298880) (.leaf 34598794230))) (.node 35317956960 (.node 34996481520 (.leaf 34763688960) (.leaf 35151676560)) (.node 35487932480 (.leaf 35384469120) (.leaf 35550749520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 36781224480 (.node 36382151520 (.node 36279825120 (.node 35850054240 (.leaf 35807728320) .empty) (.leaf 36357965280)) (.node 36509633160 (.leaf 36444968560) (.leaf 36614944080))) (.node 37402004640 (.node 36908202240 (.leaf 36839422620) (.leaf 37169212080)) (.node 37828791000 (.leaf 37446346080) (.leaf 37927280160))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 35588162610 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 33987713760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 30474662400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 22475063520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 39147948840 (.node 38818159380 (.node 38488369920 (.node 38177979840 (.leaf 38128970880) .empty) (.leaf 38510540640)) (.node 39024498240 (.leaf 38850491680) (.leaf 39042637920))) (.node 39629509920 (.node 39574735200 (.node 39212613440 (.leaf 39180778560) .empty) (.leaf 39602122560)) (.node 39684284640 (.leaf 39656897280) (.leaf 39807527760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40971490560 (.node 40638929760 (.node 40298978720 (.node 40195515360 (.leaf 40106832480) .empty) (.leaf 40505905440)) (.node 40775454720 (.leaf 40661100480) (.leaf 40828233600))) (.node 41222190240 (.node 41171027040 (.leaf 41058787770) (.leaf 41204283120)) (.node 41320679400 (.leaf 41256014800) (.leaf 41592270720))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 40069419390 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 42475688640 (.node 42235221600 (.node 41980258320 (.node 41902660800 (.leaf 41703124320) .empty) (.leaf 42213050880)) (.node 42310047780 (.leaf 42241268160) (.leaf 42368245920))) (.node 42937294400 (.node 42639837240 (.leaf 42601038480) (.leaf 42767318880)) (.node 43299416160 (.leaf 42989026080) (.leaf 43661537920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 44622658080 (.node 44357564160 (.node 44123143680 (.node 43997793840 (.leaf 43958995080) .empty) (.leaf 44288784540)) (.node 44385781440 (.leaf 44363610720) (.leaf 44618574000))) (.node 45006561600 (.node 44895708000 (.leaf 44696171520) (.leaf 44907801120)) (.node 45394549200 (.leaf 45278152920) (.leaf 45427805280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 43831513440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41691031200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46859772960 (.node 46067061040 (.node 45770598720 (.node 45627341760 (.leaf 45540044550) .empty) (.leaf 45959902560)) (.node 46403316960 (.leaf 46092926880) (.leaf 46791304560))) (.node 47269141920 (.node 46941935040 (.node 46914547680 (.leaf 46887160320) .empty) (.leaf 47024097120)) (.node 47450883480 (.leaf 47418053760) (.leaf 47489682240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48472584160 (.node 48088291680 (.node 47800072320 (.node 47780672940 (.leaf 47748340640) .empty) (.leaf 47855499120)) (.node 48124571040 (.leaf 48110462400) (.leaf 48420852480))) (.node 49065508800 (.node 48770041320 (.leaf 48671552160) (.leaf 48919693680)) (.node 49196827680 (.leaf 49152486240) (.leaf 49429620240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47574334080 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50712963840 (.node 50166796680 (.node 50021301330 (.node 49983888240 (.leaf 49817607840) .empty) (.leaf 50153863760)) (.node 50283192960 (.leaf 50240867040) (.leaf 50319007200))) (.node 51048082800 (.node 50791104000 (.leaf 50748778080) (.leaf 51010669710)) (.node 51214363200 (.leaf 51116345280) (.leaf 51272561340))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 52921508640 (.node 52559386880 (.node 52112277360 (.node 51966462240 (.leaf 51835143360) .empty) (.leaf 52261929720)) (.node 52843911120 (.leaf 52611118560) (.leaf 52907400000))) (.node 53251298100 (.node 53176471920 (.leaf 52943679360) (.leaf 53231898720)) (.node 53457636960 (.leaf 53283630400) (.leaf 53542288800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51602350800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49759409700 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45458038080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54628654080 (.node 54144810720 (.node 54007873920 (.node 53762829120 (.leaf 53613917280) .empty) (.leaf 54117423360)) (.node 54199585440 (.leaf 54172198080) (.leaf 54240666480))) (.node 55261372320 (.node 55072068480 (.node 54964910000 (.leaf 54939044160) .empty) (.leaf 55230034860)) (.node 55491926490 (.leaf 55404629280) (.leaf 55559824320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56481294870 (.node 56124169920 (.node 55921946080 (.node 55753818120 (.leaf 55637421840) .empty) (.leaf 56025409440)) (.node 56335799520 (.leaf 56136263040) (.leaf 56413397040))) (.node 56743186500 (.node 56668360320 (.leaf 56646189600) (.leaf 56674406880)) (.node 57008311360 (.leaf 56908827360) (.leaf 57034177200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55573932960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58240465920 (.node 57732554880 (.node 57370433120 (.node 57266969760 (.leaf 57200457600) .empty) (.leaf 57610032480)) (.node 58094676640 (.leaf 58042944960) (.leaf 58162325760))) (.node 58556282400 (.node 58392133800 (.leaf 58264652160) (.leaf 58430932560)) (.node 58721923260 (.leaf 58663725120) (.leaf 58790702880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 59809780800 (.node 59340939840 (.node 59129310240 (.node 59051712720 (.leaf 58818920160) .empty) (.leaf 59328846720)) (.node 59711291640 (.leaf 59439700320) (.leaf 59775956240))) (.node 60203737440 (.node 59860944000 (.leaf 59827687920) (.leaf 60060480480)) (.node 60370870560 (.leaf 60256516320) (.leaf 60393041280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 58796749440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57072975960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61989333120 (.node 61402461120 (.node 61224443280 (.node 60962551650 (.leaf 60925138560) .empty) (.leaf 61375073760)) (.node 61457235840 (.leaf 61429848480) (.leaf 61819357600))) (.node 62504802360 (.node 62181479360 (.leaf 62007472800) (.leaf 62213811660)) (.node 62543601120 (.leaf 62521430400) (.leaf 62853991200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 64192548420 (.node 63629966400 (.node 63203180040 (.node 63104690880 (.leaf 63053527680) .empty) (.leaf 63585624960)) (.node 64103719680 (.leaf 63862758960) (.leaf 64123768800))) (.node 64674005760 (.node 64522337880 (.leaf 64250746560) (.leaf 64649819520)) (.node 64871526720 (.leaf 64752145920) (.leaf 65181916800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62905722880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 66545416080 (.node 65880294480 (.node 65647501920 (.node 65544038560 (.leaf 65481221520) .empty) (.leaf 65714014080)) (.node 66399600960 (.leaf 66268282080) (.leaf 66433176810))) (.node 66750203520 (.node 66630403840 (.leaf 66578672160) (.leaf 66695068440)) (.node 66790301760 (.leaf 66778208640) (.leaf 66992525600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 67890775680 (.node 67653099360 (.node 67354647360 (.node 67340538720 (.leaf 67277049840) .empty) (.leaf 67609610640)) (.node 67684436820 (.leaf 67665037440) (.leaf 67716769120))) (.node 68441012640 (.node 68014226280 (.leaf 67975427520) (.leaf 68047056000)) (.node 68660111520 (.leaf 68632724160) (.leaf 68673805200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 67044257280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 65443808430 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60732992320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 53581087560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 38126248160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 78 28932789600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (78 * (maximumGapScale / 10) : ℕ) 41171027040 =
      [0, 9378214560, 38311004160, 38311004160, 55870214400, 56535336000, 59594895360, 64051210080, 64383770880, 65580989760, 80479713600, 83206712160, 86332783680, 91786780800, 97506826560, 98105436000, 99103118400, 108747381600, 112472062560, 116728840800, 121584228480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 78 41171027040 = 28932789600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 78 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 78 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 78 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 78 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 78 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 78 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 78 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 78 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 78 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 78 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 78 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 78 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 78 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 78 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 78 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 78 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 78 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 78 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 78 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 78 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 78 20 phases = true := by
  decide +kernel

theorem exactSample_53_78 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ)/10) =
      ((28932789600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 78 (by decide) 28932789600 41171027040 phases ?_ phasesBound witnessGap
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
