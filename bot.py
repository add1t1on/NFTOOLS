import asyncio
import bisect
import colorsys
import html
import itertools
import json
import logging
import math
import os
import re
import secrets
import time
from datetime import datetime
from io import BytesIO
from pathlib import Path

import aiohttp
from dotenv import load_dotenv
from aiogram import Bot, Dispatcher, F
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest, TelegramRetryAfter
from aiogram.filters import Command, CommandStart
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (CallbackQuery, InlineKeyboardButton,
                           InlineKeyboardMarkup, KeyboardButton, LabeledPrice,
                           Message, PreCheckoutQuery, ReplyKeyboardMarkup)

try:
    from aiogram.types import LinkPreviewOptions
except ImportError:
    LinkPreviewOptions = None

try:
    from PIL import Image
except ImportError:
    Image = None

load_dotenv()


def env_float(name, default):
    raw = (os.getenv(name, "") or "").replace(",", ".").strip()
    try:
        return float(raw) if raw else float(default)
    except ValueError:
        return float(default)


def env_int(name, default):
    raw = (os.getenv(name, "") or "").strip()
    try:
        return int(float(raw)) if raw else int(default)
    except ValueError:
        return int(default)


NANO = 1_000_000_000
DAY = 86400
PAGE = 24
API = "https://api.tgmrkt.io/api/v1"
DATA_FILE = Path("bot_data.json")
COLOR_FILE = Path("model_colors.json")
MARKET_FILE = Path("market_model.json")
COLOR_VER = 8
BRAND = "NFT TOOLS"

BOT_TOKEN = (os.getenv("BOT_TOKEN") or "").strip().strip('"').strip("'")
MRKT_TOKEN = (
    os.getenv("MRKT_TOKEN") or os.getenv("MRKT_COOKIE") or os.getenv("TOKEN") or ""
).strip().replace("access_token=", "").strip('"').strip("'")

TOKEN_FILE = Path("mrkt_token.txt")
if TOKEN_FILE.exists():
    _tf = TOKEN_FILE.read_text(encoding="utf-8").strip()
    if _tf:
        MRKT_TOKEN = _tf


def set_token(raw):
    global MRKT_TOKEN
    MRKT_TOKEN = (raw or "").strip().replace("access_token=", "").strip('"').strip("'")
    try:
        TOKEN_FILE.write_text(MRKT_TOKEN, encoding="utf-8")
    except Exception:
        pass
    return MRKT_TOKEN


OWNER_ID = env_int("OWNER_ID", 0)
CURRENCY = (os.getenv("CURRENCY") or "GRAM").strip()
SUPPORT = (os.getenv("SUPPORT") or "@Silentmrkt_bot").strip()
SEARCH_MSG = "🔎 Идет поиск...\n\nЕсли заметили ошибку или баг — напишите в поддержку " + SUPPORT

MIN_PROFIT = env_float("MIN_PROFIT", 0.5)
SWEEP_BUDGET = max(10, env_int("SWEEP_BUDGET", 40))
REQUEST_DELAY = max(0.15, env_float("REQUEST_DELAY", 0.3))
LISTING_INTERVAL = max(5, env_int("LISTING_INTERVAL", 10))
LISTING_PAGES = max(1, env_int("LISTING_PAGES", 2))
LISTING_COOLDOWN = max(1.0, env_float("LISTING_COOLDOWN", 10))
RESULT_LIMIT = max(1, env_int("RESULT_LIMIT", 100))
MONO_TOL = env_float("MONO_TOL", 0.03)
HUE_TOL = env_float("HUE_TOL", 30)
NEUTRAL_SAT = env_float("NEUTRAL_SAT", 0.35)
MARKET_BUDGET = max(10, env_int("MARKET_BUDGET", 30))
MARKET_PAUSE = max(5, env_int("MARKET_PAUSE", 20))
MARKET_CAP = 40
CAST_DELAY = 0.05

PLANS = {
    "TEST": {"days": 1, "stars": 0, "title": "TEST — 24 часа"},
    "STANDART": {"days": 7, "stars": 50, "title": "STANDART — 7 дней"},
    "MONTH": {"days": 30, "stars": 150, "title": "MONTH — 30 дней"},
    "GOLD": {"days": 180, "stars": 1000, "title": "GOLD — 6 месяцев"},
}

PRESET_PROMOS = {
    "БУРМАЛДА": {"days": 10, "limit": 0},
    "K7QX-2F9D-6767": {"days": 6767, "limit": 1},
}

NAME_HUES = [
    ("onyx", -1), ("black", -1), ("white", -1), ("ivory", -1), ("silver", -1),
    ("steel", -1), ("gunmetal", -1), ("grey", -1), ("gray", -1),
    ("platinum", -1), ("charcoal", -1), ("moonstone", -1), ("pearl", -1),
    ("golden", 45), ("gold", 45), ("amber", 40), ("mustard", 50),
    ("yellow", 55), ("lemon", 55), ("sand", 40), ("caramel", 30),
    ("copper", 25), ("bronze", 30), ("chocolate", 25), ("brown", 25),
    ("crimson", 350), ("ruby", 350), ("cherry", 350), ("strawberry", 340),
    ("raspberry", 330), ("burgundy", 350), ("scarlet", 5), ("red", 5),
    ("coral", 10), ("fire", 10), ("persimmon", 20), ("orange", 25),
    ("emerald", 140), ("malachite", 150), ("jade", 150), ("mint", 150),
    ("olive", 80), ("lime", 90), ("pistachio", 110), ("lemongrass", 80),
    ("khaki", 80), ("moss", 120), ("hunter", 140), ("pine", 140),
    ("rifle", 140), ("green", 130), ("viper", 130),
    ("turquoise", 175), ("aquamarine", 170), ("cyan", 185), ("teal", 170),
    ("azure", 210), ("sky", 205), ("marine", 215), ("navy", 235),
    ("midnight", 235), ("sapphire", 225), ("cobalt", 225), ("indigo", 250),
    ("blue", 220), ("zircon", 210),
    ("violet", 280), ("purple", 280), ("lilac", 285), ("lavender", 285),
    ("magenta", 300), ("fandango", 310), ("pink", 330), ("rose", 340),
]

PUBLIC_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Firefox/161.0",
    "Accept": "*/*",
}

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s: %(message)s")
log = logging.getLogger("NFTTOOLS")

http = None
users = {}
promos = {}
subscribers = set()
listing_users = set()
muted = set()
alerted = set()
collections = []
floor_map = {}
col_ts = 0.0
sweep_offset = 0
key_offset = 0
market_offset = 0
market = {}
model_colors = {}
model_failed = set()
viewers = {}
sid_gen = itertools.count(1)
search_tasks = {}
stop_events = {}
last_send = {}
listing_task = None
market_task = None
listing_sent = 0
listing_cycles = 0
FEE = 0.02
_lock = asyncio.Lock()
_last = 0.0
_delay = REQUEST_DELAY


def listing_label(chat):
    return "🚫 Выкл листинг" if chat in listing_users else "🆕 Новый листинг"


MENU_LABELS = {
    "🔥 Ниже рынка", "🎨 Монохром", "💎 Дешёвые", "🆕 Новый листинг",
    "🚫 Выкл листинг", "🧪 Проверка", "⚡ Быстрая покупка", "📚 Коллекции",
    "👤 Профиль", "💳 Тарифы", "🛑 Стоп", "🛠 Управление",
}


# ------------------------------------------------------------------ данные

def save_json(path, data):
    try:
        path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    except Exception:
        log.exception("save %s", path)


def load_data():
    global users, promos, subscribers, sweep_offset, model_colors, alerted, market
    if DATA_FILE.exists():
        try:
            d = json.loads(DATA_FILE.read_text(encoding="utf-8"))
            users = d.get("users", {}) or {}
            promos = d.get("promos", {}) or {}
            subscribers = set(d.get("subscribers", []))
            alerted = set(d.get("alerted", []))
            sweep_offset = int(d.get("sweep_offset", 0))
        except Exception:
            log.exception("load")
    if COLOR_FILE.exists():
        try:
            raw = json.loads(COLOR_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict) and raw.get("v") == COLOR_VER:
                model_colors = {k: v for k, v in (raw.get("items") or {}).items()
                                if v in (0, 1)}
        except Exception:
            model_colors = {}
    if MARKET_FILE.exists():
        try:
            raw = json.loads(MARKET_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                market = {k: v for k, v in raw.items()
                          if isinstance(v, dict) and isinstance(v.get("p"), list)}
        except Exception:
            market = {}
    for code, cfg in PRESET_PROMOS.items():
        if code not in promos:
            promos[code] = {"days": cfg["days"], "limit": cfg["limit"],
                            "used": 0, "by": []}
    save_data()


def save_data():
    save_json(DATA_FILE, {
        "users": users, "promos": promos,
        "subscribers": list(subscribers),
        "alerted": list(alerted)[-15000:],
        "sweep_offset": sweep_offset,
    })


def save_colors():
    save_json(COLOR_FILE, {"v": COLOR_VER, "items": model_colors})


def save_market():
    save_json(MARKET_FILE, market)


# ------------------------------------------------------------------ доступ

def is_owner(uid):
    return bool(OWNER_ID) and int(uid) == OWNER_ID


def touch_id(uid):
    return users.setdefault(str(uid), {
        "until": 0.0, "plan": "", "promo": "", "test": False,
        "name": "", "username": ""})


def touch(u):
    rec = touch_id(u.id)
    rec["name"] = u.full_name or ""
    rec["username"] = u.username or ""
    return rec


def until_of(uid):
    return float(touch_id(uid).get("until") or 0.0)


def has_access(uid):
    return True if is_owner(uid) else until_of(uid) > time.time()


def days_left(uid):
    return max(0, math.ceil((until_of(uid) - time.time()) / DAY))


def fdate(ts):
    return datetime.fromtimestamp(ts).strftime("%d.%m.%Y %H:%M")


def add_days(uid, days):
    rec = touch_id(uid)
    rec["until"] = max(time.time(), float(rec.get("until") or 0.0)) + days * DAY
    save_data()
    return rec["until"]


def activate_promo(uid, raw):
    code = (raw or "").strip().upper().replace(" ", "")
    p = promos.get(code)
    if not p:
        return False, "❌ Промокод не найден"
    if uid in p.get("by", []):
        return False, "⚠️ Код уже активирован"
    if p.get("limit") and p.get("used", 0) >= p["limit"]:
        return False, "⚠️ Лимит активаций исчерпан"
    until = add_days(uid, p["days"])
    p["used"] = p.get("used", 0) + 1
    p.setdefault("by", []).append(uid)
    touch_id(uid)["promo"] = code
    save_data()
    return True, "✅ +%d дн.\nДоступ до %s" % (p["days"], fdate(until))


def random_code_name():
    ab = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    while True:
        code = ("NFT-" + "".join(secrets.choice(ab) for _ in range(4))
                + "-" + "".join(secrets.choice(ab) for _ in range(4)))
        if code not in promos:
            return code


def welcome_text(name):
    return ("👋 <b>%s</b>, привет!\n\n"
            "<b>%s</b> — поиск недооценённых подарков на MRKT.\n\n"
            "🔥 Ниже рынка — лоты дешевле своего варианта\n"
            "🎨 Монохром — модель и фон в одной гамме\n"
            "💎 Дешёвые — минимальные цены\n"
            "🆕 Новый листинг — мониторинг свежих лотов\n\n"
            "Поддержка: %s"
            % (html.escape(name or "друг"), BRAND, SUPPORT))


def welcome_kb():
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="👤 Профиль", callback_data="w:profile"),
        InlineKeyboardButton(text="💳 Тарифы", callback_data="plans:open")]])


def lock_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="💳 Тарифы", callback_data="plans:open")],
        [InlineKeyboardButton(text="🎟 Промокод", callback_data="promo")]])


def profile_text(uid):
    r = touch_id(uid)
    nick = ("@" + r["username"]) if r.get("username") else (r.get("name") or "—")
    lines = ["👤 <b>Профиль</b>", "",
             "Никнейм: <b>%s</b>" % html.escape(str(nick)),
             "ID: <code>%s</code>" % uid, ""]
    if is_owner(uid):
        lines += ["Дней осталось: <b>∞</b>",
                  "Подписка до: <b>без ограничений</b>", "", "👑 Владелец"]
    else:
        u = until_of(uid)
        if u > time.time():
            lines += ["Дней осталось: <b>%d</b>" % days_left(uid),
                      "Подписка до: <b>%s</b>" % fdate(u), "",
                      "Тариф: <b>%s</b>" % (r.get("plan") or "—")]
        else:
            lines += ["Дней осталось: <b>0</b>", "Подписка до: <b>—</b>",
                      "", "❌ Нет доступа"]
    if r.get("promo"):
        lines.append("Промокод: <code>%s</code>" % html.escape(r["promo"]))
    lines.append("Мониторинг: %s" % ("вкл" if uid in listing_users else "выкл"))
    lines.append("")
    lines.append("Поддержка: " + SUPPORT)
    return "\n".join(lines)


def profile_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎟 Промокод", callback_data="promo")],
        [InlineKeyboardButton(text="💳 Тарифы", callback_data="plans:open")]])


def plans_text(uid):
    lines = ["💳 <b>Тарифы</b>", ""]
    for c, p in PLANS.items():
        pr = "бесплатно (1 раз)" if not p["stars"] else "%d ⭐" % p["stars"]
        lines.append("• <b>%s</b> — %d дн. — %s" % (c, p["days"], pr))
    lines.append("")
    if is_owner(uid):
        lines.append("Доступ: 👑 владелец")
    elif until_of(uid) > time.time():
        lines.append("Тариф: <b>%s</b>, до %s"
                     % (touch_id(uid).get("plan") or "—", fdate(until_of(uid))))
    else:
        lines.append("Доступ: нет")
    return "\n".join(lines)


def plans_kb():
    rows = []
    for c, p in PLANS.items():
        t = ("🎁 %s — бесплатно" % c) if not p["stars"] else ("⭐ %s — %d" % (c, p["stars"]))
        rows.append([InlineKeyboardButton(text=t, callback_data="plan:%s" % c)])
    rows.append([InlineKeyboardButton(text="❌ Закрыть", callback_data="plans:close")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def owner_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="➕ Создать код", callback_data="own:new")],
        [InlineKeyboardButton(text="📋 Коды", callback_data="own:list"),
         InlineKeyboardButton(text="🗑 Удалить", callback_data="own:del")],
        [InlineKeyboardButton(text="👥 Юзеры", callback_data="own:users"),
         InlineKeyboardButton(text="📊 Статы", callback_data="own:stats")],
        [InlineKeyboardButton(text="➕ Дни", callback_data="own:grant"),
         InlineKeyboardButton(text="🚫 Забрать", callback_data="own:revoke")],
        [InlineKeyboardButton(text="📢 Рассылка", callback_data="own:cast"),
         InlineKeyboardButton(text="🧪 Тест листинга", callback_data="own:test")],
        [InlineKeyboardButton(text="❌ Закрыть", callback_data="own:close")]])


def menu(uid=None, chat=None):
    rows = [
        [KeyboardButton(text="🔥 Ниже рынка"), KeyboardButton(text="🎨 Монохром")],
        [KeyboardButton(text="💎 Дешёвые"), KeyboardButton(text=listing_label(chat))],
        [KeyboardButton(text="🧪 Проверка"), KeyboardButton(text="⚡ Быстрая покупка")],
        [KeyboardButton(text="📚 Коллекции"), KeyboardButton(text="👤 Профиль")],
        [KeyboardButton(text="💳 Тарифы"), KeyboardButton(text="🛑 Стоп")],
    ]
    if uid is not None and is_owner(uid):
        rows.append([KeyboardButton(text="🛠 Управление")])
    return ReplyKeyboardMarkup(keyboard=rows, resize_keyboard=True)


async def gate(message):
    touch(message.from_user)
    if has_access(message.from_user.id):
        return True
    await message.answer("🔒 <b>Нет доступа</b>\n\nАктивируй тариф или промокод.",
                         reply_markup=lock_kb())
    return False


async def cancel_if_button(message, state, text):
    if text in MENU_LABELS:
        await state.clear()
        await message.answer("Отменено", reply_markup=menu(message.from_user.id,
                                                           message.chat.id))
        return True
    return False


# ------------------------------------------------------------------ API

def headers():
    return {
        "Accept": "application/json, text/plain, */*",
        "Content-Type": "application/json",
        "Origin": "https://cdn.tgmrkt.io",
        "Referer": "https://cdn.tgmrkt.io/",
        "User-Agent": PUBLIC_HEADERS["User-Agent"],
        "Authorization": MRKT_TOKEN,
        "Cookie": "access_token=" + MRKT_TOKEN,
    }


async def api(method, path, payload=None):
    global _last, _delay
    err = "нет ответа"
    for attempt in range(3):
        async with _lock:
            wait = _delay - (time.monotonic() - _last)
            if wait > 0:
                await asyncio.sleep(wait)
            _last = time.monotonic()
            try:
                async with http.request(method, API + path, json=payload,
                                        headers=headers(),
                                        timeout=aiohttp.ClientTimeout(total=25)) as r:
                    code, body = r.status, await r.text()
            except asyncio.CancelledError:
                raise
            except Exception as e:
                err = str(e)[:100]
                await asyncio.sleep(1)
                continue
        if code == 429:
            _delay = min(2.0, _delay * 1.5)
            err = "429"
            await asyncio.sleep(1.5 * (attempt + 1))
            continue
        if code == 404:
            raise RuntimeError("MRKT 404 — токен не принят. Владелец: /token <uuid>")
        if code != 200:
            raise RuntimeError("MRKT HTTP %s" % code)
        _delay = max(REQUEST_DELAY, _delay * 0.97)
        return json.loads(body)
    raise RuntimeError("MRKT недоступен: " + err)


def payload(collection=None, max_price=None, cursor="", ordering="Price",
            backdrop=None):
    return {
        "count": PAGE, "cursor": cursor or "",
        "collectionNames": [collection] if collection else [],
        "modelNames": [],
        "backdropNames": [backdrop] if backdrop else [],
        "symbolNames": [],
        "minPrice": None,
        "maxPrice": int(round(max_price * NANO)) if max_price else None,
        "number": None, "isPremarket": None, "isNew": None, "luckyBuy": None,
        "luckybuyCashback": None, "giftType": None, "craftable": None,
        "isCrafted": None, "tgCanBeCraftedFrom": None, "removeSelfSales": None,
        "isTransferable": None, "availableForStaking": None, "forGame": None,
        "ordering": ordering, "lowToHigh": True, "query": None,
    }


async def page(**kw):
    d = await api("POST", "/gifts/saling", payload(**kw))
    if not isinstance(d, dict):
        return [], ""
    g = d.get("gifts")
    return (g if isinstance(g, list) else []), (d.get("cursor") or "")


async def pages(n, **kw):
    out, cur = [], ""
    for _ in range(max(1, n)):
        g, cur = await page(cursor=cur, **kw)
        out.extend(g)
        if not g or not cur:
            break
    return out


async def refresh_collections(force=False):
    global collections, floor_map, col_ts
    if collections and not force and time.time() - col_ts < 300:
        return collections
    d = await api("GET", "/gifts/collections")
    if isinstance(d, list):
        collections = [c for c in d if isinstance(c, dict) and c.get("name")]
        floor_map = {c["name"]: (c.get("floorPriceNanoTons") or 0) / NANO
                     for c in collections}
        col_ts = time.time()
    return collections


async def load_fee():
    global FEE
    try:
        d = await api("GET", "/configs")
        for i in d if isinstance(d, list) else []:
            if isinstance(i, dict) and i.get("key") == "GiftsCollectionSalesFee":
                FEE = float(i.get("value") or 0.02)
    except Exception:
        pass


def floor_of(name):
    return floor_map.get(name or "", 0.0)


# ------------------------------------------------------------------ модель рынка

def market_add(col, model, bd, p):
    for key in (col + "|" + model + "|" + bd, col + "||" + bd, col + "||"):
        e = market.setdefault(key, {"p": [], "n": 0, "ts": 0.0})
        e["n"] += 1
        e["ts"] = time.time()
        bisect.insort(e["p"], p)
        if len(e["p"]) > MARKET_CAP:
            del e["p"][MARKET_CAP:]


def variant_keys():
    out = []
    for k, e in market.items():
        parts = k.split("|")
        if len(parts) == 3 and parts[1] == "" and parts[2] and e["n"] >= 2:
            out.append(k)
    return out


def market_ref(g):
    buy = price(g)
    col = g.get("collectionName") or ""
    model = g.get("modelName") or ""
    bd = g.get("backdropName") or ""
    for key, label in ((col + "|" + model + "|" + bd, "модель+фон"),
                       (col + "||" + bd, "фон"),
                       (col + "||", "коллекция")):
        e = market.get(key)
        if not e or e["n"] < 2:
            continue
        arr = list(e["p"])
        if buy is not None and buy in arr:
            arr.remove(buy)
        if not arr:
            continue
        return arr[0], label, e["n"]
    fl = floor_of(col)
    if fl:
        return fl, "флор коллекции", 0
    return None, "", 0


async def market_builder():
    global market_offset
    while True:
        try:
            await refresh_collections()
            if collections:
                total = len(collections)
                start = market_offset % total
                order = collections[start:] + collections[:start]
                t0 = time.monotonic()
                done = 0
                for c in order:
                    if time.monotonic() - t0 > MARKET_BUDGET:
                        break
                    name = c["name"]
                    done += 1
                    try:
                        gifts = await pages(2, collection=name)
                    except asyncio.CancelledError:
                        raise
                    except Exception:
                        continue
                    for g in gifts:
                        p = price(g)
                        if not p or not tradable(g):
                            continue
                        market_add(name, g.get("modelName") or "",
                                   g.get("backdropName") or "", p)
                market_offset = (start + done) % total
                save_market()
                log.info("Рынок: ключей %d", len(market))
        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("market_builder")
        await asyncio.sleep(MARKET_PAUSE)


# ------------------------------------------------------------------ расчёт

def price(g):
    try:
        return float(g["salePrice"]) / NANO
    except (KeyError, TypeError, ValueError):
        return None


def fmt(v):
    return ("%.4f" % v).rstrip("0").rstrip(".")


def sgn(v):
    return ("+" if v >= 0 else "") + fmt(v)


def deal(g):
    buy = price(g)
    if not buy:
        return None
    ref, label, n = market_ref(g)
    if not ref:
        return None
    net = ref / (1 + FEE)
    profit = net - buy
    return {"buy": buy, "ref": ref, "ref_label": label, "ref_n": n,
            "net": net, "profit": profit, "roi": profit / buy * 100,
            "ok": profit >= MIN_PROFIT}


def tradable(g):
    if g.get("isOnSale") is False:
        return False
    if g.get("isLocked") or g.get("isLockedForSale"):
        return False
    return True


def nice_number(n):
    try:
        n = int(n)
    except (TypeError, ValueError):
        return ""
    s = str(n)
    if n < 100:
        return "номер < 100"
    if len(s) >= 3 and len(set(s)) == 1:
        return "одинаковые цифры"
    if n < 1000:
        return "номер < 1000"
    if len(s) >= 4 and s == s[::-1]:
        return "палиндром"
    if s.endswith("000"):
        return "круглый номер"
    if "777" in s or "888" in s:
        return "777/888"
    return ""


# ------------------------------------------------------------------ монохром

def rgb_hsv(value):
    try:
        v = int(value)
    except (TypeError, ValueError):
        return 0.0, 0.0, 0.0
    r, g, b = (v >> 16) & 255, (v >> 8) & 255, v & 255
    h, s, val = colorsys.rgb_to_hsv(r / 255, g / 255, b / 255)
    return h * 360, s, val


def hue_diff(a, b):
    d = abs(a - b) % 360
    return min(d, 360 - d)


def hue_close(a, b):
    if hue_diff(a, b) <= HUE_TOL:
        return True
    return 10 <= a <= 65 and 10 <= b <= 65


def name_hue(text):
    low = (text or "").lower()
    for w, h in NAME_HUES:
        if w in low:
            return h
    return None


def rgb_family(value):
    h, s, _ = rgb_hsv(value)
    if s < 0.15:
        return -1
    return h


def model_key(g):
    return g.get("modelStickerThumbnailKey") or g.get("modelStickerKey")


def combo_key(g):
    return (model_key(g) or "?") + "|" + (g.get("backdropName") or "?")


async def download(url):
    try:
        async with http.get(url, headers=PUBLIC_HEADERS,
                            timeout=aiohttp.ClientTimeout(total=15)) as r:
            return await r.read() if r.status == 200 else None
    except asyncio.CancelledError:
        raise
    except Exception:
        return None


async def nft_image(slug):
    page_bytes = await download("https://t.me/nft/" + slug)
    url = None
    if page_bytes:
        text = page_bytes.decode("utf-8", "ignore")
        m = re.search(r'property="og:image"\s+content="([^"]+)"', text)
        if m:
            url = html.unescape(m.group(1))
    if not url:
        url = "https://nft.fragment.com/gift/%s.webp" % slug
    return await download(url)


def _hue_of(samples):
    buckets = [0.0] * 36
    sat_sum = 0.0
    n = 0
    for r, g, b in samples:
        h, s, v = colorsys.rgb_to_hsv(r / 255, g / 255, b / 255)
        sat_sum += s
        n += 1
        if s < 0.12 or v < 0.08:
            continue
        buckets[int(h * 36) % 36] += s * v
    if n == 0:
        return 0.0, 0.0
    avg = sat_sum / n
    best, bi = -1.0, 0
    for i in range(36):
        sc = buckets[i] + 0.7 * buckets[(i - 1) % 36] + 0.7 * buckets[(i + 1) % 36]
        if sc > best:
            best, bi = sc, i
    if best <= 0:
        return 0.0, avg
    return bi * 10 + 5.0, avg


def analyze_mono(data):
    if Image is None:
        return None
    try:
        img = Image.open(BytesIO(data)).convert("RGB")
    except Exception:
        return None
    w, h = img.size
    if w < 24 or h < 24:
        return None
    px = img.load()
    cs = max(3, min(w, h) // 10)
    corners = []
    for cx, cy in [(0, 0), (w - 1, 0), (0, h - 1), (w - 1, h - 1)]:
        x0 = 0 if cx == 0 else w - cs
        y0 = 0 if cy == 0 else h - cs
        for x in range(x0, x0 + cs):
            for y in range(y0, y0 + cs):
                corners.append(px[x, y])
    c_hue, c_sat = _hue_of(corners)
    x0, x1 = int(w * 0.30), int(w * 0.70)
    y0, y1 = int(h * 0.20), int(h * 0.64)
    like = tot = 0
    model = []
    for x in range(x0, x1, 2):
        for y in range(y0, y1, 2):
            r, g, b = px[x, y]
            hh, ss, vv = colorsys.rgb_to_hsv(r / 255, g / 255, b / 255)
            if vv < 0.08:
                continue
            tot += 1
            if hue_diff(hh * 360, c_hue) <= HUE_TOL or (ss < 0.12 and c_sat < 0.12):
                like += 1
            else:
                model.append((r, g, b))
    if tot == 0:
        return None
    if 1.0 - like / float(tot) <= 0.40:
        return True
    if not model:
        return True
    neut = 0
    for r, g, b in model:
        if colorsys.rgb_to_hsv(r / 255, g / 255, b / 255)[1] < 0.15:
            neut += 1
    if neut / len(model) > 0.6:
        return c_sat < 0.15
    m_hue, _ = _hue_of(model)
    return hue_close(m_hue, c_hue)


async def ensure_mono(g):
    key = combo_key(g)
    if key in model_colors or key in model_failed:
        return
    slug = g.get("name")
    if not isinstance(slug, str):
        model_failed.add(key)
        return
    data = await nft_image(slug)
    if not data:
        model_failed.add(key)
        return
    res = analyze_mono(data)
    if res is None:
        model_failed.add(key)
        return
    model_colors[key] = 1 if res else 0


async def prefetch(gifts, limit=40):
    todo = [g for g in gifts
            if combo_key(g) not in model_colors
            and combo_key(g) not in model_failed][:limit]
    if not todo or Image is None:
        return
    sem = asyncio.Semaphore(4)

    async def one(g):
        async with sem:
            await ensure_mono(g)

    await asyncio.gather(*(one(g) for g in todo), return_exceptions=True)
    save_colors()


def is_mono(g):
    key = combo_key(g)
    if key in model_colors:
        return bool(model_colors[key])
    fb = rgb_family(g.get("backdropColorsCenterColor"))
    fm = name_hue(g.get("modelName") or g.get("modelTitle"))
    if fb is None or fm is None:
        return False
    if fb < 0 and fm < 0:
        return True
    if fb < 0 or fm < 0:
        return False
    return hue_close(fm, fb)


# ------------------------------------------------------------------ карточка

def nft_link(g):
    n = g.get("name")
    return ("https://t.me/nft/" + n
            if isinstance(n, str) and re.fullmatch(r"[A-Za-z0-9]+-\d+", n) else None)


def buy_link(g):
    i = str(g.get("id") or "").replace("-", "")
    return ("https://t.me/mrkt/app?startapp=" + i
            if re.fullmatch(r"[0-9a-fA-F]{32}", i) else None)


def card(g, title=""):
    d = deal(g)
    link = nft_link(g)
    lines = []
    if title:
        lines.append("<b>%s</b>" % html.escape(title))
    if link:
        lines.append(link)
    head = "🎁 <b>%s</b>" % html.escape(str(g.get("title") or ""))
    if g.get("number") is not None:
        head += " #%s" % g["number"]
    lines.append(head)
    if price(g):
        lines.append("💰 Цена: <b>%s %s</b>" % (fmt(price(g)), CURRENCY))
    if g.get("modelName"):
        lines.append("Модель: %s" % html.escape(str(g["modelName"])))
    if g.get("backdropName"):
        lines.append("Фон: %s" % html.escape(str(g["backdropName"])))
    if is_mono(g):
        lines.append("🎨 Монохром")
    nn = nice_number(g.get("number"))
    if nn:
        lines.append("🔢 " + nn)
    if g.get("holder"):
        lines.append("Площадка: %s" % html.escape(str(g["holder"])))
    if d:
        lines.append("")
        suffix = (" · %d лотов" % d["ref_n"]) if d["ref_n"] else ""
        lines.append("📊 Рынок (%s): <b>%s</b>%s"
                     % (d["ref_label"], fmt(d["ref"]), suffix))
        lines.append("🔁 На руки при продаже: <b>%s</b>" % fmt(d["net"]))
        lines.append("📈 Профит: <b>%s %s</b> (%s%.1f%%)"
                     % (sgn(d["profit"]), CURRENCY,
                        "+" if d["roi"] >= 0 else "", d["roi"]))
        lines.append("✅ ОКУП" if d["ok"] else "❌ НЕ ОКУП")
    return "\n".join(lines)[:3500]


def preview(g):
    link = nft_link(g)
    if LinkPreviewOptions is not None and link:
        return {"link_preview_options": LinkPreviewOptions(
            url=link, prefer_large_media=True, show_above_text=True)}
    return {"disable_web_page_preview": not bool(link)}


def noprev():
    if LinkPreviewOptions is not None:
        return {"link_preview_options": LinkPreviewOptions(is_disabled=True)}
    return {"disable_web_page_preview": True}


def buy_kb(g):
    u = buy_link(g)
    if not u:
        return None
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🛒 Купить в MRKT", url=u)]])


async def send_card(bot, chat, g, title):
    if chat in muted or chat not in listing_users:
        return
    now = time.monotonic()
    wait = LISTING_COOLDOWN - (now - last_send.get(chat, 0))
    if wait > 0:
        await asyncio.sleep(wait)
    if chat in muted or chat not in listing_users:
        return
    last_send[chat] = time.monotonic()
    text, kb = card(g, title), buy_kb(g)
    try:
        await bot.send_message(chat, text, reply_markup=kb, **preview(g))
    except TelegramRetryAfter as e:
        await asyncio.sleep(e.retry_after + 1)
    except Exception:
        try:
            await bot.send_message(chat, text, reply_markup=kb, **noprev())
        except Exception:
            pass


def vkb(sid, st, g):
    rows = [[
        InlineKeyboardButton(text="◀️", callback_data="n:%d:-1" % sid),
        InlineKeyboardButton(text="%d/%d" % (st["i"] + 1, len(st["items"])),
                             callback_data="noop"),
        InlineKeyboardButton(text="▶️", callback_data="n:%d:1" % sid)]]
    u = buy_link(g)
    if u:
        rows.append([InlineKeyboardButton(text="🛒 Купить в MRKT", url=u)])
    rows.append([InlineKeyboardButton(text="❌ Закрыть", callback_data="c:%d" % sid)])
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def render(bot, sid):
    st = viewers.get(sid)
    if not st:
        return
    g = st["items"][st["i"]]
    text, kb = card(g, st["title"]), vkb(sid, st, g)
    if st["msg"]:
        try:
            await bot.edit_message_text(text, chat_id=st["chat"],
                                        message_id=st["msg"], reply_markup=kb,
                                        **preview(g))
            return
        except TelegramBadRequest as e:
            if "not modified" in str(e):
                return
            st["msg"] = None
        except Exception:
            st["msg"] = None
    try:
        m = await bot.send_message(st["chat"], text, reply_markup=kb, **preview(g))
        st["msg"] = m.message_id
    except Exception:
        try:
            m = await bot.send_message(st["chat"], text, reply_markup=kb, **noprev())
            st["msg"] = m.message_id
        except Exception:
            pass


async def viewer(message, items, title):
    if not items:
        await message.answer(title + ": ничего не найдено",
                             reply_markup=menu(message.from_user.id, message.chat.id))
        return
    sid = next(sid_gen)
    viewers[sid] = {"chat": message.chat.id, "msg": None,
                    "items": items[:RESULT_LIMIT], "i": 0, "title": title}
    await render(message.bot, sid)


# ------------------------------------------------------------------ поиски

async def sweep(mode, stop=None):
    global sweep_offset, key_offset
    await refresh_collections()
    out, seen_id = [], set()
    t0 = time.monotonic()

    if collections:
        total = len(collections)
        start = sweep_offset % total
        order = collections[start:] + collections[:start]
        done = 0
        for c in order:
            if stop is not None and stop.is_set():
                break
            if time.monotonic() - t0 > SWEEP_BUDGET:
                break
            name = c["name"]
            fl = floor_of(name)
            done += 1
            if fl <= 0:
                continue
            limit = (fl / (1 + FEE) - MIN_PROFIT) if mode == "deals" else fl * (1 + MONO_TOL)
            if limit <= 0:
                continue
            try:
                gifts = await pages(1, collection=name, max_price=limit)
            except asyncio.CancelledError:
                raise
            except Exception:
                continue
            for g in gifts:
                b = price(g)
                if b is None or b > limit + 1e-9 or not tradable(g):
                    continue
                gid = str(g.get("id"))
                if gid in seen_id:
                    continue
                seen_id.add(gid)
                out.append(g)
        sweep_offset = (start + done) % total

    keys = variant_keys()
    if keys:
        keys.sort()
        kt = len(keys)
        ks = key_offset % kt
        korder = keys[ks:] + keys[:ks]
        kdone = 0
        for key in korder:
            if stop is not None and stop.is_set():
                break
            if time.monotonic() - t0 > SWEEP_BUDGET:
                break
            parts = key.split("|")
            col, bd = parts[0], parts[2]
            kdone += 1
            arr = market[key]["p"]
            if not arr:
                continue
            ref = arr[0]
            limit = (ref / (1 + FEE) - MIN_PROFIT) if mode == "deals" else ref * (1 + MONO_TOL)
            if limit <= 0:
                continue
            try:
                gifts = await pages(1, collection=col, backdrop=bd, max_price=limit)
            except asyncio.CancelledError:
                raise
            except Exception:
                continue
            for g in gifts:
                b = price(g)
                if b is None or b > limit + 1e-9 or not tradable(g):
                    continue
                gid = str(g.get("id"))
                if gid in seen_id:
                    continue
                seen_id.add(gid)
                out.append(g)
        key_offset = (ks + kdone) % kt

    if mode == "mono" and out:
        await prefetch(out, 40)
        out = [g for g in out if is_mono(g)]

    per, res = {}, []
    for g in out:
        col = g.get("collectionName") or ""
        if per.get(col, 0) >= 3:
            continue
        per[col] = per.get(col, 0) + 1
        res.append(g)
    save_data()
    res.sort(key=lambda g: -((deal(g) or {}).get("profit") or 0))
    return res


async def cheap():
    await refresh_collections()
    gifts = await pages(4)
    per, out = {}, []
    for g in gifts:
        if price(g) is None:
            continue
        col = g.get("collectionName") or ""
        if per.get(col, 0) >= 3:
            continue
        per[col] = per.get(col, 0) + 1
        out.append(g)
    out.sort(key=lambda g: price(g) or 0)
    return out


def listing_eval(g):
    """(заголовок, deal) если лот заслуживает уведомления, иначе (None, None)."""
    d = deal(g)
    if not d:
        return None, None
    col_floor = floor_of(g.get("collectionName"))
    if d["profit"] >= MIN_PROFIT:
        return "🆕 Окуп %s %s" % (sgn(d["profit"]), CURRENCY), d
    nn = nice_number(g.get("number"))
    if nn and d["buy"] <= d["ref"]:
        return "🔢 %s · не дороже рынка" % nn, d
    if col_floor and d["buy"] < col_floor - 1e-9:
        return "🔥 Ниже флора коллекции", d
    return None, None


async def listing_loop(bot):
    global alerted, listing_sent, listing_cycles
    while listing_users:
        listing_cycles += 1
        try:
            await refresh_collections()
            candidates = []
            feed = await pages(LISTING_PAGES, ordering="None")
            for g in feed:
                gid = str(g.get("id"))
                if gid in alerted:
                    continue
                alerted.add(gid)
                candidates.append(g)
            candidates += await sweep("deals")
            for g in candidates:
                alerted.add(str(g.get("id")))
            sent = 0
            for g in candidates:
                if sent >= 3:
                    break
                if not tradable(g):
                    continue
                title, d = listing_eval(g)
                if not title:
                    continue
                for chat in list(listing_users):
                    await send_card(bot, chat, g, title)
                sent += 1
            if len(alerted) > 20000:
                alerted = set(list(alerted)[-10000:])
            log.info("Листинг: цикл %d, новых %d, отправлено %d, ключей рынка %d",
                     listing_cycles, len(candidates), sent, len(market))
            if sent:
                listing_sent += sent
                save_data()
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if "404" in str(e):
                log.error("Токен MRKT недействителен — пришли /token <uuid>")
            else:
                log.exception("listing")
        for _ in range(LISTING_INTERVAL * 2):
            if not listing_users:
                break
            await asyncio.sleep(0.5)


def clear_task(chat, task):
    if search_tasks.get(chat) is task:
        search_tasks.pop(chat, None)
        stop_events.pop(chat, None)


async def run_search(message, factory, title):
    chat = message.chat.id
    old = search_tasks.get(chat)
    if old is not None:
        if old.done():
            clear_task(chat, old)
        else:
            await message.answer("Поиск уже идёт. Нажми 🛑 Стоп")
            return
    stop = asyncio.Event()
    task = asyncio.create_task(factory(stop))
    search_tasks[chat] = task
    stop_events[chat] = stop
    task.add_done_callback(lambda t: clear_task(chat, t))
    try:
        await task
    except asyncio.CancelledError:
        try:
            await message.answer("🛑 Остановлено",
                                 reply_markup=menu(message.from_user.id, chat))
        except Exception:
            pass
    except Exception as e:
        log.exception(title)
        msg = str(e)
        if "404" in msg:
            msg = "Токен MRKT протух — пришли боту /token <uuid>"
        await message.answer("Ошибка: " + html.escape(msg[:300]) +
                             "\n\nПоддержка: " + SUPPORT,
                             reply_markup=menu(message.from_user.id, chat))
    finally:
        clear_task(chat, task)


# ------------------------------------------------------------------ состояния

class QuickBuy(StatesGroup):
    collection = State()
    max_price = State()


class Promo(StatesGroup):
    code = State()


class Owner(StatesGroup):
    promo_name = State()
    days = State()
    limit = State()
    delete = State()
    grant_id = State()
    grant_days = State()
    revoke = State()
    broadcast = State()


# ------------------------------------------------------------------ main

async def main():
    global http, listing_task, market_task
    if not BOT_TOKEN:
        raise SystemExit("Заполни BOT_TOKEN в .env")
    if not MRKT_TOKEN:
        raise SystemExit("Заполни MRKT_TOKEN в .env или пришли /token после старта")
    if len(MRKT_TOKEN) != 36:
        log.warning("MRKT_TOKEN длина %d (ожидается 36) — проверь .env",
                    len(MRKT_TOKEN))
    load_data()
    log.info("%s | токен %s…%s (длина %d) | ключей рынка %d", BRAND,
             MRKT_TOKEN[:4], MRKT_TOKEN[-4:], len(MRKT_TOKEN), len(market))
    bot = Bot(BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()

    async with aiohttp.ClientSession() as session:
        http = session
        for attempt in range(1, 4):
            try:
                await load_fee()
                await refresh_collections(force=True)
                log.info("MRKT: токен принят, коллекций %d", len(collections))
                break
            except Exception as exc:
                log.error("MRKT не принял токен (%s). Пришли боту /token <uuid>", exc)
                await asyncio.sleep(3)
        else:
            log.warning("Стартую без валидного токена — поиск молчит до /token")
        log.info("Комиссия %g%%, порог профита %s", FEE * 100, fmt(MIN_PROFIT))

        @dp.message(Command("token"))
        async def cmd_token(message: Message):
            if not is_owner(message.from_user.id):
                await message.answer("⛔ Только для владельца")
                return
            parts = (message.text or "").split(maxsplit=1)
            if len(parts) < 2:
                await message.answer("Формат: /token <uuid>")
                return
            t = set_token(parts[1])
            if len(t) != 36:
                await message.answer("❌ Длина %d, нужен UUID из 36 символов" % len(t))
                return
            try:
                await api("GET", "/configs")
                await refresh_collections(force=True)
                await load_fee()
                await message.answer("✅ Токен принят и сохранён, бот работает")
            except Exception as e:
                await message.answer("❌ MRKT отклонил: %s" % html.escape(str(e)[:200]))

        @dp.message(Promo.code)
        async def promo_in(message: Message, state: FSMContext):
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            await state.clear()
            ok, info = activate_promo(message.from_user.id, t)
            await message.answer(info, reply_markup=menu(message.from_user.id,
                                                         message.chat.id))

        @dp.message(Owner.promo_name)
        async def own_pname(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            if t in ("-", "рандом", "random"):
                code = random_code_name()
            else:
                code = t.upper().replace(" ", "")
            if len(code) < 3 or len(code) > 32:
                await message.answer("Имя кода 3–32 символа. Попробуй ещё.")
                return
            if not re.fullmatch(r"[A-ZА-Я0-9\-]+", code):
                await message.answer("Допустимы буквы, цифры и дефис. Попробуй ещё.")
                return
            if code in promos:
                await message.answer("Такой код уже есть. Придумай другой или «-».")
                return
            await state.update_data(code=code)
            await state.set_state(Owner.days)
            await message.answer("Код <code>%s</code>.\nСколько дней даёт?" % code)

        @dp.message(Owner.days)
        async def own_days(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            try:
                d = int(t)
                if d <= 0:
                    raise ValueError
            except ValueError:
                await message.answer("Число дней больше 0")
                return
            await state.update_data(days=d)
            await state.set_state(Owner.limit)
            await message.answer("Сколько активаций? (0 — без лимита)")

        @dp.message(Owner.limit)
        async def own_limit(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            try:
                lim = int(t)
                if lim < 0:
                    raise ValueError
            except ValueError:
                await message.answer("Число 0 или больше")
                return
            data = await state.get_data()
            await state.clear()
            code = data.get("code") or random_code_name()
            promos[code] = {"days": int(data["days"]), "limit": lim,
                            "used": 0, "by": []}
            save_data()
            await message.answer("✅ <code>%s</code>\n%d дн., активаций %s"
                                 % (code, data["days"], lim or "∞"))

        @dp.message(Owner.delete)
        async def own_del(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            await state.clear()
            if promos.pop(t.upper(), None) is None:
                await message.answer("Код не найден")
            else:
                save_data()
                await message.answer("🗑 Удалён")

        @dp.message(Owner.grant_id)
        async def own_gid(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            try:
                uid = int(t)
            except ValueError:
                await message.answer("Числовой ID")
                return
            await state.update_data(uid=uid)
            await state.set_state(Owner.grant_days)
            await message.answer("Сколько дней?")

        @dp.message(Owner.grant_days)
        async def own_gd(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            try:
                d = int(t)
                if d <= 0:
                    raise ValueError
            except ValueError:
                await message.answer("Число больше 0")
                return
            data = await state.get_data()
            await state.clear()
            u = add_days(data["uid"], d)
            await message.answer("✅ +%d дн., до %s" % (d, fdate(u)))

        @dp.message(Owner.revoke)
        async def own_rev(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            await state.clear()
            try:
                uid = int(t)
            except ValueError:
                await message.answer("Числовой ID")
                return
            rec = users.get(str(uid))
            if not rec:
                await message.answer("Не найден")
                return
            rec["until"] = 0.0
            save_data()
            await message.answer("🚫 Доступ снят")

        @dp.message(Owner.broadcast)
        async def own_cast(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await state.clear()
                return
            if (message.text or "").strip() in MENU_LABELS:
                await state.clear()
                await message.answer("Рассылка отменена")
                return
            await state.clear()
            text = message.text or (message.caption or "")
            targets = sorted({int(u) for u in users.keys()} | set(subscribers))
            sent = fail = 0
            photo = message.photo[-1].file_id if message.photo else None
            for uid in targets:
                try:
                    if photo:
                        cap = text[:1024] or None
                        try:
                            await bot.send_photo(uid, photo, caption=cap)
                        except TelegramBadRequest:
                            await bot.send_photo(uid, photo, caption=cap,
                                                 parse_mode=None)
                        if len(text) > 1024:
                            await bot.send_message(uid, text[1024:])
                    else:
                        try:
                            await bot.send_message(uid, text)
                        except TelegramBadRequest:
                            await bot.send_message(uid, text, parse_mode=None)
                    sent += 1
                except TelegramRetryAfter as e:
                    await asyncio.sleep(e.retry_after + 1)
                    fail += 1
                except Exception:
                    fail += 1
                await asyncio.sleep(CAST_DELAY)
            await message.answer("📢 Отправлено: <b>%d</b>\nНе доставлено: <b>%d</b>"
                                 % (sent, fail))

        @dp.message(QuickBuy.collection)
        async def qb_col(message: Message, state: FSMContext):
            name = (message.text or "").strip()
            if await cancel_if_button(message, state, name):
                return
            await refresh_collections()
            if name.casefold() != "all":
                match = next((c["name"] for c in collections
                              if c["name"].casefold() == name.casefold()), None)
                if not match:
                    await message.answer("Нет такой коллекции. 📚 Коллекции или all")
                    return
                name = match
            await state.update_data(collection=name)
            await state.set_state(QuickBuy.max_price)
            await message.answer("Макс. цена в %s (0 — без лимита)" % CURRENCY)

        @dp.message(QuickBuy.max_price)
        async def qb_max(message: Message, state: FSMContext):
            t = (message.text or "").strip()
            if await cancel_if_button(message, state, t):
                return
            try:
                mx = float(t.replace(",", "."))
                if mx < 0:
                    raise ValueError
            except ValueError:
                await message.answer("Число или 0")
                return
            data = await state.get_data()
            await state.clear()
            name = data.get("collection", "all")

            async def job(stop):
                await message.answer(SEARCH_MSG)
                if name == "all":
                    gifts = await pages(4, max_price=mx or None)
                else:
                    gifts = await pages(3, collection=name, max_price=mx or None)
                items = [g for g in gifts if price(g)]
                items.sort(key=lambda g: price(g))
                if not stop.is_set():
                    await viewer(message, items, "⚡ " + name)
            await run_search(message, job, "Быстрая покупка")

        @dp.message(CommandStart())
        async def start(message: Message):
            touch(message.from_user)
            subscribers.add(message.chat.id)
            muted.discard(message.chat.id)
            save_data()
            name = message.from_user.first_name or "друг"
            await message.answer(welcome_text(name), reply_markup=welcome_kb(),
                                 **noprev())
            await message.answer("Меню", reply_markup=menu(message.from_user.id,
                                                           message.chat.id))

        @dp.message(Command("id"))
        async def cmd_id(message: Message):
            await message.answer("ID: <code>%s</code>" % message.from_user.id)

        @dp.message(Command("owner"))
        async def cmd_owner(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await message.answer("⛔ Только для владельца")
                return
            await state.clear()
            await message.answer("🛠 <b>Управление</b>", reply_markup=owner_kb())

        @dp.pre_checkout_query()
        async def pre(q: PreCheckoutQuery):
            await q.answer(ok=True)

        @dp.message(F.successful_payment)
        async def paid(message: Message):
            p = message.successful_payment
            parts = (p.invoice_payload or "").split(":")
            plan = parts[1] if len(parts) > 1 else None
            if plan not in PLANS or p.currency != "XTR":
                await message.answer("⚠️ Платёж не распознан. Поддержка: " + SUPPORT)
                return
            u = add_days(message.from_user.id, PLANS[plan]["days"])
            touch_id(message.from_user.id)["plan"] = plan
            save_data()
            await message.answer("✅ Оплата %d ⭐\nТариф %s\nДо %s"
                                 % (p.total_amount, plan, fdate(u)),
                                 reply_markup=menu(message.from_user.id,
                                                   message.chat.id))

        @dp.message(F.text == "👤 Профиль")
        async def prof(message: Message):
            touch(message.from_user)
            await message.answer(profile_text(message.from_user.id),
                                 reply_markup=profile_kb())

        @dp.message(F.text == "💳 Тарифы")
        async def plans(message: Message):
            touch(message.from_user)
            await message.answer(plans_text(message.from_user.id),
                                 reply_markup=plans_kb())

        @dp.message(F.text == "🛠 Управление")
        async def owner_panel(message: Message, state: FSMContext):
            if not is_owner(message.from_user.id):
                await message.answer("⛔ Только для владельца")
                return
            await state.clear()
            await message.answer("🛠 <b>Управление</b>", reply_markup=owner_kb())

        @dp.message(F.text == "🧪 Проверка")
        async def check(message: Message):
            if not await gate(message):
                return
            try:
                gifts, _ = await page(ordering="None")
            except Exception as e:
                await message.answer("❌ " + html.escape(str(e)[:300]))
                return
            await message.answer("✅ API работает · ключей рынка %d" % len(market))
            await viewer(message, [g for g in gifts if price(g)][:10], "🧪 Проверка")

        @dp.message(F.text == "🔥 Ниже рынка")
        async def below(message: Message):
            if not await gate(message):
                return

            async def job(stop):
                await message.answer(SEARCH_MSG)
                items = await sweep("deals", stop)
                if not stop.is_set():
                    await viewer(message, items, "🔥 Ниже рынка")
            await run_search(message, job, "Ниже рынка")

        @dp.message(F.text == "🎨 Монохром")
        async def mono(message: Message):
            if not await gate(message):
                return

            async def job(stop):
                await message.answer(SEARCH_MSG)
                items = await sweep("mono", stop)
                if not stop.is_set():
                    await viewer(message, items, "🎨 Монохром")
            await run_search(message, job, "Монохром")

        @dp.message(F.text == "💎 Дешёвые")
        async def cheap_h(message: Message):
            if not await gate(message):
                return

            async def job(stop):
                await message.answer(SEARCH_MSG)
                items = await cheap()
                if not stop.is_set():
                    await viewer(message, items, "💎 Дешёвые")
            await run_search(message, job, "Дешёвые")

        @dp.message(F.text.in_({"🆕 Новый листинг", "🚫 Выкл листинг"}))
        async def toggle_listing(message: Message):
            global listing_task
            if not await gate(message):
                return
            chat = message.chat.id
            if chat in listing_users:
                listing_users.discard(chat)
                await message.answer("🚫 Мониторинг выключен",
                                     reply_markup=menu(message.from_user.id, chat))
                return
            listing_users.add(chat)
            muted.discard(chat)
            if listing_task is None or listing_task.done():
                listing_task = asyncio.create_task(listing_loop(bot))
            await message.answer(
                "🆕 <b>Мониторинг включён</b>\n\n"
                "Профит от <b>%s %s</b> к рынку своего варианта\n"
                "Проверка каждые %d сек\n"
                "Пауза между сообщениями %g сек"
                % (fmt(MIN_PROFIT), CURRENCY, LISTING_INTERVAL, LISTING_COOLDOWN),
                reply_markup=menu(message.from_user.id, chat))

        @dp.message(F.text == "⚡ Быстрая покупка")
        async def qb_start(message: Message, state: FSMContext):
            if not await gate(message):
                return
            await state.set_state(QuickBuy.collection)
            await message.answer("Коллекция (имя) или all")

        @dp.message(F.text == "📚 Коллекции")
        async def cols(message: Message):
            if not await gate(message):
                return
            await refresh_collections()
            rows = sorted(collections, key=lambda c: floor_of(c["name"]))
            lines = ["%s — %s" % (html.escape(c["name"]), fmt(floor_of(c["name"])))
                     for c in rows]
            for i in range(0, len(lines), 60):
                await message.answer("\n".join(lines[i:i + 60]))

        @dp.message(F.text == "🛑 Стоп")
        async def stop_all(message: Message):
            chat = message.chat.id
            listing_users.discard(chat)
            muted.add(chat)
            ev = stop_events.pop(chat, None)
            task = search_tasks.pop(chat, None)
            if ev is not None:
                ev.set()
            if task is not None and not task.done():
                task.cancel()
                await asyncio.gather(task, return_exceptions=True)
            await message.answer("🛑 Остановлено",
                                 reply_markup=menu(message.from_user.id, chat))

        @dp.callback_query(F.data == "w:profile")
        async def cb_wprof(cb: CallbackQuery):
            touch(cb.from_user)
            await cb.message.answer(profile_text(cb.from_user.id),
                                    reply_markup=profile_kb())
            await cb.answer()

        @dp.callback_query(F.data == "plans:open")
        async def cb_plans(cb: CallbackQuery):
            touch(cb.from_user)
            try:
                await cb.message.edit_text(plans_text(cb.from_user.id),
                                           reply_markup=plans_kb())
            except TelegramBadRequest:
                await cb.message.answer(plans_text(cb.from_user.id),
                                        reply_markup=plans_kb())
            await cb.answer()

        @dp.callback_query(F.data == "plans:close")
        async def cb_pc(cb: CallbackQuery):
            try:
                await cb.message.delete()
            except Exception:
                pass
            await cb.answer()

        @dp.callback_query(F.data.startswith("plan:"))
        async def cb_plan(cb: CallbackQuery):
            code = cb.data.split(":")[1]
            if code not in PLANS:
                await cb.answer()
                return
            uid = cb.from_user.id
            touch_id(uid)
            if code == "TEST":
                r = users[str(uid)]
                if r.get("test"):
                    await cb.answer("TEST уже использован", show_alert=True)
                    return
                r["test"] = True
                r["plan"] = "TEST"
                u = add_days(uid, 1)
                save_data()
                await cb.message.answer("🎁 TEST активирован\nДо %s" % fdate(u),
                                        reply_markup=menu(uid, cb.message.chat.id))
                await cb.answer()
                return
            p = PLANS[code]
            await cb.message.answer_invoice(
                title=p["title"], description="Доступ на %d дн." % p["days"],
                payload="plan:%s:%d" % (code, uid), provider_token="",
                currency="XTR",
                prices=[LabeledPrice(label=p["title"], amount=p["stars"])])
            await cb.answer()

        @dp.callback_query(F.data == "promo")
        async def cb_promo(cb: CallbackQuery, state: FSMContext):
            await state.set_state(Promo.code)
            await cb.message.answer("🎟 Введи промокод")
            await cb.answer()

        @dp.callback_query(F.data.startswith("own:"))
        async def cb_own(cb: CallbackQuery, state: FSMContext):
            if not is_owner(cb.from_user.id):
                await cb.answer("⛔ Только для владельца", show_alert=True)
                return
            a = cb.data.split(":")[1]
            if a == "new":
                await state.set_state(Owner.promo_name)
                await cb.message.answer(
                    "Имя кода: напиши своё (например BURMALDA2) или пришли «-» / "
                    "нажми 🎲 для случайного.",
                    reply_markup=InlineKeyboardMarkup(inline_keyboard=[[
                        InlineKeyboardButton(text="🎲 Рандом",
                                             callback_data="own:rand")]]))
            elif a == "rand":
                code = random_code_name()
                await state.update_data(code=code)
                await state.set_state(Owner.days)
                await cb.message.answer("Код <code>%s</code>.\nСколько дней даёт?"
                                        % code)
            elif a == "cast":
                await state.set_state(Owner.broadcast)
                await cb.message.answer(
                    "📢 Пришли сообщение для рассылки (текст или фото с подписью).\n"
                    "Получат все пользователи базы.\nОтмена — любая кнопка меню.")
            elif a == "test":
                await cb.answer("Сканирую…")
                try:
                    items = await sweep("deals")
                except Exception as e:
                    await cb.message.answer("Ошибка скана: %s"
                                            % html.escape(str(e)[:200]))
                    await cb.answer()
                    return
                lines = ["🧪 <b>Тест листинга</b>",
                         "Кандидатов сейчас: <b>%d</b>" % len(items),
                         "Циклов: %d, отправлено всего: %d"
                         % (listing_cycles, listing_sent),
                         "Ключей рынка: %d" % len(market), ""]
                if items:
                    for g in items[:5]:
                        d = deal(g)
                        lines.append("%s #%s · %s %s · профит %s (%s)"
                                     % (html.escape(str(g.get("collectionName"))),
                                        g.get("number"), fmt(price(g)), CURRENCY,
                                        sgn(d["profit"]) if d else "—",
                                        d["ref_label"] if d else "—"))
                else:
                    lines.append("Сделок по порогу %s %s сейчас нет — это норма: "
                                 "лот должен быть дешевле рынка своего варианта."
                                 % (fmt(MIN_PROFIT), CURRENCY))
                await cb.message.answer("\n".join(lines)[:3500])
            elif a == "list":
                rows = ["<code>%s</code> — %d дн., %d/%s"
                        % (c, p.get("days", 0), p.get("used", 0),
                           p.get("limit") or "∞") for c, p in promos.items()]
                if rows:
                    for i in range(0, len(rows), 30):
                        await cb.message.answer("\n".join(rows[i:i + 30]))
                else:
                    await cb.message.answer("Кодов нет")
            elif a == "del":
                await state.set_state(Owner.delete)
                await cb.message.answer("Какой код удалить?")
            elif a == "users":
                rows = []
                for uid, rec in users.items():
                    u = float(rec.get("until") or 0)
                    nick = ("@" + rec["username"]) if rec.get("username") \
                        else (rec.get("name") or uid)
                    rows.append("%s <code>%s</code> %s%s"
                                % ("✅" if u > time.time() else "❌", uid,
                                   html.escape(str(nick)),
                                   " до " + fdate(u) if u else ""))
                if rows:
                    for i in range(0, len(rows), 30):
                        await cb.message.answer("\n".join(rows[i:i + 30]))
                else:
                    await cb.message.answer("Юзеров нет")
            elif a == "stats":
                act = sum(1 for u in users.values()
                          if float(u.get("until") or 0) > time.time())
                await cb.message.answer(
                    "📊 Юзеров: <b>%d</b>\nАктивных: <b>%d</b>\n"
                    "Кодов: <b>%d</b>\nМониторинг: <b>%d</b>\n"
                    "Листинг: циклов <b>%d</b>, отправлено <b>%d</b>\n"
                    "Ключей рынка: <b>%d</b>\nМоно-вердиктов: <b>%d</b>"
                    % (len(users), act, len(promos), len(listing_users),
                       listing_cycles, listing_sent, len(market),
                       len(model_colors)))
            elif a == "grant":
                await state.set_state(Owner.grant_id)
                await cb.message.answer("Кому выдать дни? ID")
            elif a == "revoke":
                await state.set_state(Owner.revoke)
                await cb.message.answer("У кого забрать? ID")
            elif a == "close":
                try:
                    await cb.message.delete()
                except Exception:
                    pass
            await cb.answer()

        @dp.callback_query(F.data == "noop")
        async def cb_noop(cb: CallbackQuery):
            await cb.answer()

        @dp.callback_query(F.data.startswith("n:"))
        async def cb_nav(cb: CallbackQuery):
            try:
                _, s, d = cb.data.split(":")
                sid, dl = int(s), int(d)
            except ValueError:
                await cb.answer()
                return
            st = viewers.get(sid)
            if not st:
                await cb.answer("Карточка устарела", show_alert=True)
                return
            ni = max(0, min(len(st["items"]) - 1, st["i"] + dl))
            if ni == st["i"]:
                await cb.answer("Край списка")
                return
            st["i"] = ni
            await cb.answer()
            await render(cb.bot, sid)

        @dp.callback_query(F.data.startswith("c:"))
        async def cb_close(cb: CallbackQuery):
            try:
                viewers.pop(int(cb.data.split(":")[1]), None)
            except ValueError:
                pass
            try:
                await cb.message.delete()
            except Exception:
                pass
            await cb.answer()

        @dp.message()
        async def fallback(message: Message):
            touch(message.from_user)
            await message.answer("Выбери раздел",
                                 reply_markup=menu(message.from_user.id,
                                                   message.chat.id))

        market_task = asyncio.create_task(market_builder())
        try:
            await bot.delete_webhook(drop_pending_updates=True)
            await dp.start_polling(bot)
        finally:
            listing_users.clear()
            if listing_task is not None:
                listing_task.cancel()
                await asyncio.gather(listing_task, return_exceptions=True)
            if market_task is not None:
                market_task.cancel()
                await asyncio.gather(market_task, return_exceptions=True)
            save_data()
            save_colors()
            save_market()
        await bot.session.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except (KeyboardInterrupt, SystemExit):
        pass