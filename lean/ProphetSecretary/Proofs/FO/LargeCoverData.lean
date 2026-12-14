module

public import ProphetSecretary.Proofs.FO.LargeCoverRects

/-! The 182 consecutive groups with identical horizontal endpoints in
free-order/supplement/boxes.txt. Coverage follows by kernel computation on
the integer coordinates, independently of the score checks. -/

@[expose] public section
namespace Sharp.FO.Large
open Big

def strip1 : List Rect :=
  [rect1, rect2, rect3, rect4, rect5, rect6, rect7, rect8, rect9, rect10, rect11]
def strip2 : List Rect :=
  [rect12, rect13, rect14, rect15, rect16, rect17, rect18, rect19, rect20, rect21, rect22, rect23]
def strip3 : List Rect :=
  [rect24, rect25, rect26, rect27, rect28, rect29, rect30, rect31, rect32, rect33, rect34]
def strip4 : List Rect :=
  [rect35, rect36, rect37, rect38, rect39, rect40, rect41, rect42, rect43, rect44, rect45, rect46, rect47]
def strip5 : List Rect :=
  [rect48, rect49, rect50, rect51, rect52, rect53, rect54, rect55, rect56, rect57, rect58, rect59, rect60]
def strip6 : List Rect :=
  [rect61, rect62, rect63, rect64, rect65, rect66, rect67, rect68, rect69, rect70, rect71, rect72, rect73, rect74, rect75]
def strip7 : List Rect :=
  [rect76, rect77, rect78, rect79, rect80, rect81, rect82, rect83, rect84, rect85, rect86, rect87, rect88, rect89, rect90, rect91, rect92]
def strip8 : List Rect :=
  [rect93, rect94, rect95, rect96, rect97, rect98, rect99, rect100, rect101, rect102, rect103, rect104, rect105, rect106, rect107, rect108]
def strip9 : List Rect :=
  [rect109, rect110, rect111, rect112, rect113, rect114, rect115, rect116, rect117, rect118, rect119, rect120, rect121, rect122, rect123, rect124, rect125]
def strip10 : List Rect :=
  [rect126, rect127, rect128, rect129, rect130, rect131, rect132, rect133, rect134, rect135, rect136, rect137, rect138, rect139, rect140, rect141, rect142, rect143, rect144]
def strip11 : List Rect :=
  [rect145, rect146, rect147, rect148, rect149, rect150, rect151, rect152, rect153, rect154, rect155, rect156, rect157, rect158, rect159, rect160, rect161, rect162]
def strip12 : List Rect :=
  [rect163, rect164, rect165, rect166, rect167, rect168, rect169, rect170, rect171, rect172, rect173, rect174, rect175, rect176, rect177, rect178, rect179, rect180, rect181, rect182, rect183]
def strip13 : List Rect :=
  [rect184, rect185, rect186, rect187, rect188, rect189, rect190, rect191, rect192, rect193, rect194, rect195, rect196, rect197, rect198, rect199, rect200, rect201, rect202, rect203, rect204]
def strip14 : List Rect :=
  [rect205, rect206, rect207, rect208, rect209, rect210, rect211, rect212, rect213, rect214, rect215, rect216, rect217, rect218, rect219, rect220, rect221, rect222, rect223, rect224]
def strip15 : List Rect :=
  [rect225, rect226, rect227, rect228, rect229, rect230, rect231, rect232, rect233, rect234, rect235, rect236, rect237, rect238, rect239, rect240, rect241, rect242, rect243, rect244]
def strip16 : List Rect :=
  [rect245, rect246, rect247, rect248, rect249, rect250, rect251, rect252, rect253, rect254, rect255, rect256, rect257, rect258, rect259, rect260, rect261, rect262, rect263, rect264, rect265]
def strip17 : List Rect :=
  [rect266, rect267, rect268, rect269, rect270, rect271, rect272, rect273, rect274, rect275, rect276, rect277, rect278, rect279, rect280, rect281, rect282, rect283, rect284, rect285, rect286]
def strip18 : List Rect :=
  [rect287, rect288, rect289, rect290, rect291, rect292, rect293, rect294, rect295, rect296, rect297, rect298, rect299, rect300, rect301, rect302, rect303, rect304, rect305, rect306, rect307, rect308]
def strip19 : List Rect :=
  [rect309, rect310, rect311, rect312, rect313, rect314, rect315, rect316, rect317, rect318, rect319, rect320, rect321, rect322, rect323, rect324, rect325, rect326, rect327, rect328, rect329, rect330]
def strip20 : List Rect :=
  [rect331, rect332, rect333, rect334, rect335, rect336, rect337, rect338, rect339, rect340, rect341, rect342, rect343, rect344, rect345, rect346, rect347, rect348, rect349, rect350, rect351]
def strip21 : List Rect :=
  [rect352, rect353, rect354, rect355, rect356, rect357, rect358, rect359, rect360, rect361, rect362, rect363, rect364, rect365, rect366, rect367, rect368, rect369, rect370, rect371, rect372]
def strip22 : List Rect :=
  [rect373, rect374, rect375, rect376, rect377, rect378, rect379, rect380, rect381, rect382, rect383, rect384, rect385, rect386, rect387, rect388, rect389, rect390, rect391, rect392]
def strip23 : List Rect :=
  [rect393, rect394, rect395, rect396, rect397, rect398, rect399, rect400, rect401, rect402, rect403, rect404, rect405, rect406, rect407, rect408, rect409, rect410, rect411, rect412, rect413]
def strip24 : List Rect :=
  [rect414, rect415, rect416, rect417, rect418, rect419, rect420, rect421, rect422, rect423, rect424, rect425, rect426, rect427, rect428, rect429, rect430, rect431, rect432, rect433]
def strip25 : List Rect :=
  [rect434, rect435, rect436, rect437, rect438, rect439, rect440, rect441, rect442, rect443, rect444, rect445, rect446, rect447, rect448, rect449, rect450, rect451]
def strip26 : List Rect :=
  [rect452, rect453, rect454, rect455, rect456, rect457, rect458, rect459, rect460, rect461, rect462, rect463, rect464, rect465, rect466, rect467, rect468, rect469]
def strip27 : List Rect :=
  [rect470, rect471, rect472, rect473, rect474, rect475, rect476, rect477, rect478, rect479, rect480, rect481, rect482, rect483, rect484, rect485, rect486, rect487]
def strip28 : List Rect :=
  [rect488, rect489, rect490, rect491, rect492, rect493, rect494, rect495, rect496, rect497, rect498, rect499, rect500, rect501, rect502, rect503, rect504, rect505]
def strip29 : List Rect :=
  [rect506, rect507, rect508, rect509, rect510, rect511, rect512, rect513, rect514, rect515, rect516, rect517, rect518, rect519, rect520, rect521, rect522, rect523]
def strip30 : List Rect :=
  [rect524, rect525, rect526, rect527, rect528, rect529, rect530, rect531, rect532, rect533, rect534, rect535, rect536, rect537, rect538, rect539, rect540, rect541]
def strip31 : List Rect :=
  [rect542, rect543, rect544, rect545, rect546, rect547, rect548, rect549, rect550, rect551, rect552, rect553, rect554, rect555, rect556, rect557, rect558, rect559]
def strip32 : List Rect :=
  [rect560, rect561, rect562, rect563, rect564, rect565, rect566, rect567, rect568, rect569, rect570, rect571, rect572, rect573, rect574, rect575, rect576, rect577]
def strip33 : List Rect :=
  [rect578, rect579, rect580, rect581, rect582, rect583, rect584, rect585, rect586, rect587, rect588, rect589, rect590, rect591, rect592, rect593, rect594]
def strip34 : List Rect :=
  [rect595, rect596, rect597, rect598, rect599, rect600, rect601, rect602, rect603, rect604, rect605, rect606, rect607, rect608, rect609, rect610, rect611]
def strip35 : List Rect :=
  [rect612, rect613, rect614, rect615, rect616, rect617, rect618, rect619, rect620, rect621, rect622, rect623, rect624, rect625, rect626, rect627, rect628, rect629]
def strip36 : List Rect :=
  [rect630, rect631, rect632, rect633, rect634, rect635, rect636, rect637, rect638, rect639, rect640, rect641, rect642, rect643, rect644, rect645, rect646, rect647]
def strip37 : List Rect :=
  [rect648, rect649, rect650, rect651, rect652, rect653, rect654, rect655, rect656, rect657, rect658, rect659, rect660, rect661, rect662, rect663, rect664]
def strip38 : List Rect :=
  [rect665, rect666, rect667, rect668, rect669, rect670, rect671, rect672, rect673, rect674, rect675, rect676, rect677, rect678, rect679, rect680]
def strip39 : List Rect :=
  [rect681, rect682, rect683, rect684, rect685, rect686, rect687, rect688, rect689, rect690, rect691, rect692, rect693, rect694, rect695, rect696, rect697, rect698]
def strip40 : List Rect :=
  [rect699, rect700, rect701, rect702, rect703, rect704, rect705, rect706, rect707, rect708, rect709, rect710, rect711, rect712, rect713, rect714, rect715]
def strip41 : List Rect :=
  [rect716, rect717, rect718, rect719, rect720, rect721, rect722, rect723, rect724, rect725, rect726, rect727, rect728, rect729, rect730, rect731, rect732, rect733, rect734]
def strip42 : List Rect :=
  [rect735, rect736, rect737, rect738, rect739, rect740, rect741, rect742, rect743, rect744, rect745, rect746, rect747, rect748, rect749, rect750]
def strip43 : List Rect :=
  [rect751, rect752, rect753, rect754, rect755, rect756, rect757, rect758, rect759, rect760, rect761, rect762, rect763, rect764, rect765]
def strip44 : List Rect :=
  [rect766, rect767, rect768, rect769, rect770, rect771, rect772, rect773, rect774, rect775, rect776, rect777, rect778, rect779]
def strip45 : List Rect :=
  [rect780, rect781, rect782, rect783, rect784, rect785, rect786, rect787, rect788, rect789, rect790, rect791, rect792]
def strip46 : List Rect :=
  [rect793, rect794, rect795, rect796, rect797, rect798, rect799, rect800, rect801, rect802, rect803, rect804, rect805]
def strip47 : List Rect :=
  [rect806, rect807, rect808, rect809, rect810, rect811, rect812, rect813, rect814, rect815, rect816, rect817, rect818]
def strip48 : List Rect :=
  [rect819, rect820, rect821, rect822, rect823, rect824, rect825, rect826, rect827, rect828, rect829, rect830, rect831]
def strip49 : List Rect :=
  [rect832, rect833, rect834, rect835, rect836, rect837, rect838, rect839, rect840, rect841, rect842, rect843, rect844]
def strip50 : List Rect :=
  [rect845, rect846, rect847, rect848, rect849, rect850, rect851, rect852, rect853, rect854, rect855, rect856, rect857]
def strip51 : List Rect :=
  [rect858, rect859, rect860, rect861, rect862, rect863, rect864, rect865, rect866, rect867, rect868, rect869, rect870, rect871]
def strip52 : List Rect :=
  [rect872, rect873, rect874, rect875, rect876, rect877, rect878, rect879, rect880, rect881, rect882, rect883, rect884, rect885, rect886]
def strip53 : List Rect :=
  [rect887, rect888, rect889, rect890, rect891, rect892, rect893, rect894, rect895, rect896, rect897, rect898, rect899, rect900, rect901]
def strip54 : List Rect :=
  [rect902, rect903, rect904, rect905, rect906, rect907, rect908, rect909, rect910, rect911, rect912, rect913, rect914, rect915, rect916]
def strip55 : List Rect :=
  [rect917, rect918, rect919, rect920, rect921, rect922, rect923, rect924, rect925, rect926, rect927, rect928, rect929]
def strip56 : List Rect :=
  [rect930, rect931, rect932, rect933, rect934, rect935, rect936, rect937, rect938, rect939, rect940, rect941, rect942, rect943]
def strip57 : List Rect :=
  [rect944, rect945, rect946, rect947, rect948, rect949, rect950, rect951, rect952, rect953, rect954, rect955, rect956, rect957]
def strip58 : List Rect :=
  [rect958, rect959, rect960, rect961, rect962, rect963, rect964, rect965, rect966, rect967, rect968, rect969]
def strip59 : List Rect :=
  [rect970, rect971, rect972, rect973, rect974, rect975, rect976, rect977, rect978, rect979, rect980, rect981]
def strip60 : List Rect :=
  [rect982, rect983, rect984, rect985, rect986, rect987, rect988, rect989, rect990, rect991, rect992, rect993, rect994]
def strip61 : List Rect :=
  [rect995, rect996, rect997, rect998, rect999, rect1000, rect1001, rect1002, rect1003, rect1004, rect1005, rect1006, rect1007]
def strip62 : List Rect :=
  [rect1008, rect1009, rect1010, rect1011, rect1012, rect1013, rect1014, rect1015, rect1016, rect1017, rect1018, rect1019]
def strip63 : List Rect :=
  [rect1020, rect1021, rect1022, rect1023, rect1024, rect1025, rect1026, rect1027, rect1028, rect1029, rect1030, rect1031]
def strip64 : List Rect :=
  [rect1032, rect1033, rect1034, rect1035, rect1036, rect1037, rect1038, rect1039, rect1040, rect1041, rect1042, rect1043]
def strip65 : List Rect :=
  [rect1044, rect1045, rect1046, rect1047, rect1048, rect1049, rect1050, rect1051, rect1052, rect1053, rect1054, rect1055, rect1056]
def strip66 : List Rect :=
  [rect1057, rect1058, rect1059, rect1060, rect1061, rect1062, rect1063, rect1064, rect1065, rect1066, rect1067, rect1068, rect1069, rect1070]
def strip67 : List Rect :=
  [rect1071, rect1072, rect1073, rect1074, rect1075, rect1076, rect1077, rect1078, rect1079, rect1080, rect1081, rect1082]
def strip68 : List Rect :=
  [rect1083, rect1084, rect1085, rect1086, rect1087, rect1088, rect1089, rect1090, rect1091, rect1092, rect1093, rect1094]
def strip69 : List Rect :=
  [rect1095, rect1096, rect1097, rect1098, rect1099, rect1100, rect1101, rect1102, rect1103, rect1104, rect1105, rect1106, rect1107]
def strip70 : List Rect :=
  [rect1108, rect1109, rect1110, rect1111, rect1112, rect1113, rect1114, rect1115, rect1116, rect1117, rect1118, rect1119, rect1120]
def strip71 : List Rect :=
  [rect1121, rect1122, rect1123, rect1124, rect1125, rect1126, rect1127, rect1128, rect1129, rect1130, rect1131]
def strip72 : List Rect :=
  [rect1132, rect1133, rect1134, rect1135, rect1136, rect1137, rect1138, rect1139, rect1140, rect1141, rect1142]
def strip73 : List Rect :=
  [rect1143, rect1144, rect1145, rect1146, rect1147, rect1148, rect1149, rect1150, rect1151, rect1152, rect1153, rect1154]
def strip74 : List Rect :=
  [rect1155, rect1156, rect1157, rect1158, rect1159, rect1160, rect1161, rect1162, rect1163, rect1164, rect1165, rect1166, rect1167]
def strip75 : List Rect :=
  [rect1168, rect1169, rect1170, rect1171, rect1172, rect1173, rect1174, rect1175, rect1176, rect1177, rect1178]
def strip76 : List Rect :=
  [rect1179, rect1180, rect1181, rect1182, rect1183, rect1184, rect1185, rect1186, rect1187, rect1188, rect1189]
def strip77 : List Rect :=
  [rect1190, rect1191, rect1192, rect1193, rect1194, rect1195, rect1196, rect1197, rect1198, rect1199, rect1200, rect1201, rect1202]
def strip78 : List Rect :=
  [rect1203, rect1204, rect1205, rect1206, rect1207, rect1208, rect1209, rect1210, rect1211, rect1212, rect1213]
def strip79 : List Rect :=
  [rect1214, rect1215, rect1216, rect1217, rect1218, rect1219, rect1220, rect1221, rect1222, rect1223, rect1224]
def strip80 : List Rect :=
  [rect1225, rect1226, rect1227, rect1228, rect1229, rect1230, rect1231, rect1232, rect1233, rect1234, rect1235]
def strip81 : List Rect :=
  [rect1236, rect1237, rect1238, rect1239, rect1240, rect1241, rect1242, rect1243, rect1244, rect1245, rect1246, rect1247, rect1248, rect1249]
def strip82 : List Rect :=
  [rect1250, rect1251, rect1252, rect1253, rect1254, rect1255, rect1256, rect1257, rect1258, rect1259, rect1260, rect1261]
def strip83 : List Rect :=
  [rect1262, rect1263, rect1264, rect1265, rect1266, rect1267, rect1268, rect1269, rect1270, rect1271, rect1272]
def strip84 : List Rect :=
  [rect1273, rect1274, rect1275, rect1276, rect1277, rect1278, rect1279, rect1280, rect1281]
def strip85 : List Rect :=
  [rect1282, rect1283, rect1284, rect1285, rect1286, rect1287, rect1288, rect1289, rect1290, rect1291, rect1292, rect1293]
def strip86 : List Rect :=
  [rect1294, rect1295, rect1296, rect1297, rect1298, rect1299, rect1300, rect1301, rect1302, rect1303]
def strip87 : List Rect :=
  [rect1304, rect1305, rect1306, rect1307, rect1308, rect1309, rect1310, rect1311, rect1312, rect1313]
def strip88 : List Rect :=
  [rect1314, rect1315, rect1316, rect1317, rect1318, rect1319, rect1320, rect1321, rect1322, rect1323, rect1324, rect1325, rect1326]
def strip89 : List Rect :=
  [rect1327, rect1328, rect1329, rect1330, rect1331, rect1332, rect1333, rect1334, rect1335, rect1336, rect1337, rect1338, rect1339]
def strip90 : List Rect :=
  [rect1340, rect1341, rect1342, rect1343, rect1344, rect1345, rect1346, rect1347, rect1348, rect1349, rect1350, rect1351, rect1352]
def strip91 : List Rect :=
  [rect1353, rect1354, rect1355, rect1356, rect1357, rect1358, rect1359, rect1360, rect1361, rect1362, rect1363, rect1364, rect1365]
def strip92 : List Rect :=
  [rect1366, rect1367, rect1368, rect1369, rect1370, rect1371, rect1372, rect1373, rect1374, rect1375, rect1376, rect1377, rect1378, rect1379]
def strip93 : List Rect :=
  [rect1380, rect1381, rect1382, rect1383, rect1384, rect1385, rect1386, rect1387, rect1388, rect1389, rect1390]
def strip94 : List Rect :=
  [rect1391, rect1392, rect1393, rect1394, rect1395, rect1396, rect1397, rect1398, rect1399, rect1400, rect1401, rect1402]
def strip95 : List Rect :=
  [rect1403, rect1404, rect1405, rect1406, rect1407, rect1408, rect1409, rect1410, rect1411, rect1412]
def strip96 : List Rect :=
  [rect1413, rect1414, rect1415, rect1416, rect1417, rect1418, rect1419, rect1420, rect1421, rect1422, rect1423]
def strip97 : List Rect :=
  [rect1424, rect1425, rect1426, rect1427, rect1428, rect1429, rect1430, rect1431, rect1432, rect1433, rect1434, rect1435]
def strip98 : List Rect :=
  [rect1436, rect1437, rect1438, rect1439, rect1440, rect1441, rect1442, rect1443, rect1444, rect1445, rect1446, rect1447]
def strip99 : List Rect :=
  [rect1448, rect1449, rect1450, rect1451, rect1452, rect1453, rect1454, rect1455, rect1456, rect1457, rect1458]
def strip100 : List Rect :=
  [rect1459, rect1460, rect1461, rect1462, rect1463, rect1464, rect1465, rect1466, rect1467, rect1468, rect1469]
def strip101 : List Rect :=
  [rect1470, rect1471, rect1472, rect1473, rect1474, rect1475, rect1476, rect1477, rect1478, rect1479, rect1480]
def strip102 : List Rect :=
  [rect1481, rect1482, rect1483, rect1484, rect1485, rect1486, rect1487, rect1488, rect1489, rect1490, rect1491]
def strip103 : List Rect :=
  [rect1492, rect1493, rect1494, rect1495, rect1496, rect1497, rect1498, rect1499, rect1500, rect1501, rect1502, rect1503, rect1504]
def strip104 : List Rect :=
  [rect1505, rect1506, rect1507, rect1508, rect1509, rect1510, rect1511, rect1512, rect1513, rect1514, rect1515, rect1516]
def strip105 : List Rect :=
  [rect1517, rect1518, rect1519, rect1520, rect1521, rect1522, rect1523, rect1524, rect1525, rect1526, rect1527, rect1528, rect1529]
def strip106 : List Rect :=
  [rect1530, rect1531, rect1532, rect1533, rect1534, rect1535, rect1536, rect1537, rect1538, rect1539, rect1540]
def strip107 : List Rect :=
  [rect1541, rect1542, rect1543, rect1544, rect1545, rect1546, rect1547, rect1548, rect1549, rect1550, rect1551]
def strip108 : List Rect :=
  [rect1552, rect1553, rect1554, rect1555, rect1556, rect1557, rect1558, rect1559, rect1560, rect1561, rect1562, rect1563, rect1564, rect1565]
def strip109 : List Rect :=
  [rect1566, rect1567, rect1568, rect1569, rect1570, rect1571, rect1572, rect1573, rect1574, rect1575, rect1576]
def strip110 : List Rect :=
  [rect1577, rect1578, rect1579, rect1580, rect1581, rect1582, rect1583, rect1584, rect1585, rect1586, rect1587, rect1588]
def strip111 : List Rect :=
  [rect1589, rect1590, rect1591, rect1592, rect1593, rect1594, rect1595, rect1596, rect1597, rect1598, rect1599, rect1600, rect1601, rect1602]
def strip112 : List Rect :=
  [rect1603, rect1604, rect1605, rect1606, rect1607, rect1608, rect1609, rect1610, rect1611, rect1612, rect1613, rect1614]
def strip113 : List Rect :=
  [rect1615, rect1616, rect1617, rect1618, rect1619, rect1620, rect1621, rect1622, rect1623, rect1624, rect1625, rect1626, rect1627]
def strip114 : List Rect :=
  [rect1628, rect1629, rect1630, rect1631, rect1632, rect1633, rect1634, rect1635, rect1636, rect1637, rect1638, rect1639]
def strip115 : List Rect :=
  [rect1640, rect1641, rect1642, rect1643, rect1644, rect1645, rect1646, rect1647, rect1648, rect1649, rect1650]
def strip116 : List Rect :=
  [rect1651, rect1652, rect1653, rect1654, rect1655, rect1656, rect1657, rect1658, rect1659, rect1660, rect1661, rect1662]
def strip117 : List Rect :=
  [rect1663, rect1664, rect1665, rect1666, rect1667, rect1668, rect1669, rect1670, rect1671, rect1672, rect1673, rect1674]
def strip118 : List Rect :=
  [rect1675, rect1676, rect1677, rect1678, rect1679, rect1680, rect1681, rect1682, rect1683, rect1684, rect1685, rect1686]
def strip119 : List Rect :=
  [rect1687, rect1688, rect1689, rect1690, rect1691, rect1692, rect1693, rect1694, rect1695, rect1696, rect1697, rect1698]
def strip120 : List Rect :=
  [rect1699, rect1700, rect1701, rect1702, rect1703, rect1704, rect1705, rect1706, rect1707, rect1708, rect1709, rect1710, rect1711]
def strip121 : List Rect :=
  [rect1712, rect1713, rect1714, rect1715, rect1716, rect1717, rect1718, rect1719, rect1720, rect1721, rect1722, rect1723]
def strip122 : List Rect :=
  [rect1724, rect1725, rect1726, rect1727, rect1728, rect1729, rect1730, rect1731, rect1732, rect1733, rect1734, rect1735]
def strip123 : List Rect :=
  [rect1736, rect1737, rect1738, rect1739, rect1740, rect1741, rect1742, rect1743, rect1744, rect1745, rect1746, rect1747]
def strip124 : List Rect :=
  [rect1748, rect1749, rect1750, rect1751, rect1752, rect1753, rect1754, rect1755, rect1756, rect1757]
def strip125 : List Rect :=
  [rect1758, rect1759, rect1760, rect1761, rect1762, rect1763, rect1764, rect1765, rect1766, rect1767, rect1768, rect1769]
def strip126 : List Rect :=
  [rect1770, rect1771, rect1772, rect1773, rect1774, rect1775, rect1776, rect1777, rect1778, rect1779]
def strip127 : List Rect :=
  [rect1780, rect1781, rect1782, rect1783, rect1784, rect1785, rect1786, rect1787, rect1788, rect1789, rect1790]
def strip128 : List Rect :=
  [rect1791, rect1792, rect1793, rect1794, rect1795, rect1796, rect1797, rect1798, rect1799, rect1800]
def strip129 : List Rect :=
  [rect1801, rect1802, rect1803, rect1804, rect1805, rect1806, rect1807, rect1808, rect1809, rect1810]
def strip130 : List Rect :=
  [rect1811, rect1812, rect1813, rect1814, rect1815, rect1816, rect1817, rect1818, rect1819, rect1820]
def strip131 : List Rect :=
  [rect1821, rect1822, rect1823, rect1824, rect1825, rect1826, rect1827, rect1828, rect1829]
def strip132 : List Rect :=
  [rect1830, rect1831, rect1832, rect1833, rect1834, rect1835, rect1836, rect1837, rect1838, rect1839]
def strip133 : List Rect :=
  [rect1840, rect1841, rect1842, rect1843, rect1844, rect1845, rect1846, rect1847]
def strip134 : List Rect :=
  [rect1848, rect1849, rect1850, rect1851, rect1852, rect1853, rect1854, rect1855]
def strip135 : List Rect :=
  [rect1856, rect1857, rect1858, rect1859, rect1860, rect1861, rect1862, rect1863, rect1864, rect1865, rect1866]
def strip136 : List Rect :=
  [rect1867, rect1868, rect1869, rect1870, rect1871, rect1872]
def strip137 : List Rect :=
  [rect1873, rect1874, rect1875, rect1876, rect1877, rect1878]
def strip138 : List Rect :=
  [rect1879, rect1880, rect1881, rect1882, rect1883, rect1884]
def strip139 : List Rect :=
  [rect1885, rect1886, rect1887, rect1888, rect1889, rect1890]
def strip140 : List Rect :=
  [rect1891, rect1892, rect1893, rect1894, rect1895, rect1896]
def strip141 : List Rect :=
  [rect1897, rect1898, rect1899, rect1900, rect1901, rect1902]
def strip142 : List Rect :=
  [rect1903, rect1904, rect1905, rect1906, rect1907, rect1908]
def strip143 : List Rect :=
  [rect1909, rect1910, rect1911, rect1912, rect1913, rect1914]
def strip144 : List Rect :=
  [rect1915, rect1916, rect1917, rect1918, rect1919, rect1920]
def strip145 : List Rect :=
  [rect1921, rect1922, rect1923, rect1924, rect1925, rect1926, rect1927, rect1928]
def strip146 : List Rect :=
  [rect1929, rect1930, rect1931, rect1932, rect1933]
def strip147 : List Rect :=
  [rect1934, rect1935, rect1936, rect1937]
def strip148 : List Rect :=
  [rect1938, rect1939, rect1940, rect1941]
def strip149 : List Rect :=
  [rect1942, rect1943, rect1944, rect1945, rect1946]
def strip150 : List Rect :=
  [rect1947, rect1948, rect1949, rect1950, rect1951]
def strip151 : List Rect :=
  [rect1952, rect1953, rect1954]
def strip152 : List Rect :=
  [rect1955, rect1956, rect1957, rect1958]
def strip153 : List Rect :=
  [rect1959, rect1960, rect1961]
def strip154 : List Rect :=
  [rect1962, rect1963, rect1964, rect1965, rect1966]
def strip155 : List Rect :=
  [rect1967, rect1968, rect1969]
def strip156 : List Rect :=
  [rect1970, rect1971, rect1972]
def strip157 : List Rect :=
  [rect1973, rect1974, rect1975, rect1976]
def strip158 : List Rect :=
  [rect1977, rect1978, rect1979, rect1980]
def strip159 : List Rect :=
  [rect1981, rect1982, rect1983]
def strip160 : List Rect :=
  [rect1984, rect1985, rect1986]
def strip161 : List Rect :=
  [rect1987, rect1988, rect1989]
def strip162 : List Rect :=
  [rect1990, rect1991]
def strip163 : List Rect :=
  [rect1992, rect1993]
def strip164 : List Rect :=
  [rect1994, rect1995]
def strip165 : List Rect :=
  [rect1996, rect1997]
def strip166 : List Rect :=
  [rect1998]
def strip167 : List Rect :=
  [rect1999]
def strip168 : List Rect :=
  [rect2000]
def strip169 : List Rect :=
  [rect2001]
def strip170 : List Rect :=
  [rect2002]
def strip171 : List Rect :=
  [rect2003]
def strip172 : List Rect :=
  [rect2004]
def strip173 : List Rect :=
  [rect2005]
def strip174 : List Rect :=
  [rect2006]
def strip175 : List Rect :=
  [rect2007]
def strip176 : List Rect :=
  [rect2008]
def strip177 : List Rect :=
  [rect2009]
def strip178 : List Rect :=
  [rect2010]
def strip179 : List Rect :=
  [rect2011]
def strip180 : List Rect :=
  [rect2012]
def strip181 : List Rect :=
  [rect2013]
def strip182 : List Rect :=
  [rect2014]

def strips : List (List Rect) :=
  [strip1, strip2, strip3, strip4, strip5, strip6, strip7, strip8,
   strip9, strip10, strip11, strip12, strip13, strip14, strip15, strip16,
   strip17, strip18, strip19, strip20, strip21, strip22, strip23, strip24,
   strip25, strip26, strip27, strip28, strip29, strip30, strip31, strip32,
   strip33, strip34, strip35, strip36, strip37, strip38, strip39, strip40,
   strip41, strip42, strip43, strip44, strip45, strip46, strip47, strip48,
   strip49, strip50, strip51, strip52, strip53, strip54, strip55, strip56,
   strip57, strip58, strip59, strip60, strip61, strip62, strip63, strip64,
   strip65, strip66, strip67, strip68, strip69, strip70, strip71, strip72,
   strip73, strip74, strip75, strip76, strip77, strip78, strip79, strip80,
   strip81, strip82, strip83, strip84, strip85, strip86, strip87, strip88,
   strip89, strip90, strip91, strip92, strip93, strip94, strip95, strip96,
   strip97, strip98, strip99, strip100, strip101, strip102, strip103, strip104,
   strip105, strip106, strip107, strip108, strip109, strip110, strip111, strip112,
   strip113, strip114, strip115, strip116, strip117, strip118, strip119, strip120,
   strip121, strip122, strip123, strip124, strip125, strip126, strip127, strip128,
   strip129, strip130, strip131, strip132, strip133, strip134, strip135, strip136,
   strip137, strip138, strip139, strip140, strip141, strip142, strip143, strip144,
   strip145, strip146, strip147, strip148, strip149, strip150, strip151, strip152,
   strip153, strip154, strip155, strip156, strip157, strip158, strip159, strip160,
   strip161, strip162, strip163, strip164, strip165, strip166, strip167, strip168,
   strip169, strip170, strip171, strip172, strip173, strip174, strip175, strip176,
   strip177, strip178, strip179, strip180, strip181, strip182]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem checked_strips : Cover.check strips = true := by decide +kernel

theorem cover (h : ∀ l ∈ strips, ∀ r ∈ l, r.Valid) (d v : ℝ) (hr : Region d v) :
    ∃ b : Box, b.Valid ∧ b.covers d v :=
  Cover.sound strips checked_strips h d v hr

end Sharp.FO.Large
